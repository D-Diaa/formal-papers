module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticGlue
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sobolev Pointwise Evaluation and Hilbert–Schmidt Criterion

This file develops the Sobolev-to-`C₀` embedding, ε-rescaled `L^∞` Sobolev interpolation,
pointwise chart evaluation functionals `evChart` / `evRecover`, and the Hilbert–Schmidt criterion
for operators factoring through `globalInclusion O (0 ≤ k)`.
-/

noncomputable section

open scoped Manifold ContDiff InnerProductSpace FourierTransform SchwartzMap BesselPotentialSpace
  ENNReal
open Bundle MeasureTheory Metric Set Filter Topology ContinuousLinearMap ZeroAtInfty
open PaperLib

namespace TauCeti

open PaperLib.Geometry.IndexTheory

public section

section BesselC0

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem toDistr_zero_eq_toLp (u : H^{(0 : ℝ)}(E, F)) :
    u.toDistr = (u.toLp : 𝓢'(E, F)) := by
  have h := BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply (E := E) (F := F) (p := 2) u.toLp
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply,
    BesselPotentialSpace.toLpₗᵢ_apply] at h
  exact h

private theorem memSobolev_inclusion_zero {s : ℝ} (hs0 : 0 ≤ s) (u : H^{s}(E, F)) :
    TemperedDistribution.MemSobolev s 2
      ((BesselPotentialSpace.inclusion hs0 u).toLp : 𝓢'(E, F)) := by
  have hdist : ((BesselPotentialSpace.inclusion hs0 u).toLp : 𝓢'(E, F)) = u.toDistr := by
    rw [← toDistr_zero_eq_toLp, BesselPotentialSpace.toDistr_inclusion]
  rw [hdist]
  exact u.memSobolev_toDistr

private theorem toBesselPotentialSpace_memSobolev_inclusion_zero {s : ℝ} (hs0 : 0 ≤ s)
    (u : H^{s}(E, F)) :
    (memSobolev_inclusion_zero hs0 u).toBesselPotentialSpace = u := by
  refine BesselPotentialSpace.ext ?_
  rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr, ← toDistr_zero_eq_toLp,
    BesselPotentialSpace.toDistr_inclusion]

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem norm_le_of_ae_norm_le {g : C₀(E, F)} {B : ℝ} (hB : 0 ≤ B)
    (hae : ∀ᵐ x ∂(volume : Measure E), ‖g x‖ ≤ B) : ‖g‖ ≤ B := by
  have hmax : ∀ x : E, max (‖g x‖ - B) 0 = 0 := by
    have hae0 : (fun x : E ↦ max (‖g x‖ - B) 0) =ᵐ[volume] fun _ : E ↦ (0 : ℝ) := by
      filter_upwards [hae] with x hx
      exact max_eq_right (sub_nonpos.mpr hx)
    have hcont : Continuous fun x : E ↦ max (‖g x‖ - B) 0 :=
      (g.continuous.norm.sub continuous_const).max continuous_const
    exact congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hae0)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hB]
  intro x
  change ‖g x‖ ≤ B
  have hle : ‖g x‖ - B ≤ 0 := by
    have h := hmax x
    exact (le_max_left (‖g x‖ - B) 0).trans_eq h
  linarith

/-- Continuous Sobolev embedding `H^s(E, F) →L[ℂ] C₀(E, F)` for `finrank ℝ E < 2 * s`. -/
def besselToC0 {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) : H^{s}(E, F) →L[ℂ] C₀(E, F) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hex : ∀ u : H^{s}(E, F), ∃ g : C₀(E, F),
      ((BesselPotentialSpace.inclusion hs0 u).toLp : E → F) =ᵐ[volume] g := fun u ↦
    (memSobolev_inclusion_zero hs0 u).exists_zeroAtInftyContinuousMap_ae_eq hs
  have hbd := TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
    (E := E) (F := F) hs
  let f : H^{s}(E, F) → C₀(E, F) := fun u ↦ (hex u).choose
  have hf_ae : ∀ u : H^{s}(E, F),
      ((BesselPotentialSpace.inclusion hs0 u).toLp : E → F) =ᵐ[volume] f u :=
    fun u ↦ (hex u).choose_spec
  refine LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ by
        have hae : (fun x ↦ f (u + v) x) =ᵐ[volume] fun x ↦ f u x + f v x := by
          have h1 := (hf_ae (u + v)).symm
          have h2 := Lp.coeFn_add (BesselPotentialSpace.inclusion hs0 u).toLp
            (BesselPotentialSpace.inclusion hs0 v).toLp
          filter_upwards [h1, h2, hf_ae u, hf_ae v] with x hx1 hx2 hxu hxv
          rw [hx1, map_add, BesselPotentialSpace.toLp_add]
          rw [hx2, Pi.add_apply, hxu, hxv]
        ext x
        exact congrFun (((f (u + v)).continuous.ae_eq_iff_eq volume
          ((f u).continuous.add (f v).continuous)).mp hae) x
      map_smul' := fun c u ↦ by
        have hae : (fun x ↦ f (c • u) x) =ᵐ[volume] fun x ↦ c • f u x := by
          have h1 := (hf_ae (c • u)).symm
          have h2 := Lp.coeFn_smul c (BesselPotentialSpace.inclusion hs0 u).toLp
          filter_upwards [h1, h2, hf_ae u] with x hx1 hx2 hxu
          rw [hx1, map_smul, BesselPotentialSpace.toLp_smul]
          rw [hx2, Pi.smul_apply, hxu]
        ext x
        exact congrFun (((f (c • u)).continuous.ae_eq_iff_eq volume
          (continuous_const.smul (f u).continuous)).mp hae) x }
    hbd.choose fun u ↦ by
      refine norm_le_of_ae_norm_le (mul_nonneg hbd.choose_spec.1 (norm_nonneg u)) ?_
      have hspec := hbd.choose_spec.2 (memSobolev_inclusion_zero hs0 u)
      rw [toBesselPotentialSpace_memSobolev_inclusion_zero hs0 u] at hspec
      filter_upwards [hf_ae u, hspec] with x hx1 hx2
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hx1]
      exact hx2

/-- Almost-everywhere agreement between `besselToC0 hs u` and the `L²` representative of `u`. -/
theorem toLp_ae_eq_besselToC0 {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u : H^{s}(E, F)) :
    ((BesselPotentialSpace.inclusion
        (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s) u).toLp :
      E → F) =ᵐ[volume] besselToC0 hs u := by
  dsimp only [besselToC0, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ((memSobolev_inclusion_zero _ u).exists_zeroAtInftyContinuousMap_ae_eq hs).choose_spec

/-- Integer-cast variant of `toLp_ae_eq_besselToC0` matching `((0 : ℤ) : ℝ) ≤ (k : ℝ)`. -/
theorem toLp_ae_eq_besselToC0_int {k : ℤ} (hk : Module.finrank ℝ E < 2 * (k : ℝ))
    (hk0 : (0 : ℤ) ≤ k) (u : H^{(k : ℝ)}(E, F)) :
    ((BesselPotentialSpace.inclusion (Int.cast_le.mpr hk0) u).toLp : E → F) =ᵐ[volume]
      besselToC0 hk u := by
  have h : ∀ (r : ℝ) (hr : r = 0) (hle : r ≤ (k : ℝ)),
      ((BesselPotentialSpace.inclusion hle u).toLp : E → F) =ᵐ[volume] besselToC0 hk u := by
    rintro _ rfl hle
    exact toLp_ae_eq_besselToC0 hk u
  exact h ((0 : ℤ) : ℝ) Int.cast_zero (Int.cast_le.mpr hk0)

@[simp]
theorem besselToC0_toBesselPotentialSpaceCLM {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (φ : 𝓢(E, F)) (x : E) :
    besselToC0 hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) x = φ x := by
  have hs0 : (0 : ℝ) ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hae1 := toLp_ae_eq_besselToC0 hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)
  rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero] at hae1
  have hae2 : (besselToC0 hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) : E → F) =ᵐ[volume]
      (φ : E → F) :=
    hae1.symm.trans (φ.coeFn_toLp 2 volume)
  exact congrFun (((besselToC0 hs _).continuous.ae_eq_iff_eq volume φ.continuous).mp hae2) x

theorem besselToC0_inclusion {s₁ s₂ : ℝ} (hs₁ : Module.finrank ℝ E < 2 * s₁) (h : s₁ ≤ s₂)
    (u : H^{s₂}(E, F)) :
    besselToC0 hs₁ (BesselPotentialSpace.inclusion h u) =
      besselToC0 (lt_of_lt_of_le hs₁ (by linarith)) u := by
  have hs₁0 : (0 : ℝ) ≤ s₁ := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hae1 := toLp_ae_eq_besselToC0 hs₁ (BesselPotentialSpace.inclusion h u)
  rw [BesselPotentialSpace.inclusion_inclusion h hs₁0] at hae1
  have hae2 := toLp_ae_eq_besselToC0 (lt_of_lt_of_le hs₁ (by linarith)) u
  ext x
  exact congrFun (((besselToC0 hs₁ _).continuous.ae_eq_iff_eq volume
    (besselToC0 (lt_of_lt_of_le hs₁ (by linarith)) u).continuous).mp (hae1.symm.trans hae2)) x

/-- Pointwise evaluation functional on `C₀(E, F)`. -/
def c0EvalCLM (x : E) : C₀(E, F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun g ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact g.toBCF.norm_coe_le_norm x

omit [MeasurableSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [CompleteSpace F] in
@[simp]
theorem c0EvalCLM_apply (x : E) (g : C₀(E, F)) : c0EvalCLM x g = g x := by
  dsimp only [c0EvalCLM]
  rfl

omit [MeasurableSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [CompleteSpace F] in
theorem norm_c0EvalCLM_le (x : E) : ‖(c0EvalCLM (E := E) (F := F) x)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem besselToC0_smulLeftCLM {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (φ : 𝓢(E, ℂ))
    (u : H^{s}(E, F)) (x : E) :
    besselToC0 hs (BesselPotentialSpace.smulLeftCLM s φ u) x = φ x • besselToC0 hs u x := by
  let L₁ : H^{s}(E, F) →L[ℂ] F := c0EvalCLM x ∘L besselToC0 hs ∘L
    BesselPotentialSpace.smulLeftCLM s φ
  let L₂ : H^{s}(E, F) →L[ℂ] F := φ x • (c0EvalCLM x ∘L besselToC0 hs)
  have hEq : L₁ = L₂ := BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦ by
    have hsm : BesselPotentialSpace.smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) =
        SchwartzMap.toBesselPotentialSpaceCLM s 2 (SchwartzMap.smulLeftCLM F (φ : E → ℂ) ψ) := by
      refine BesselPotentialSpace.ext ?_
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq ψ]
    simp only [L₁, L₂, comp_apply, smul_apply, c0EvalCLM_apply, hsm,
      besselToC0_toBesselPotentialSpaceCLM,
      SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth]
  exact congrArg (fun T : H^{s}(E, F) →L[ℂ] F ↦ T u) hEq

/-- **ε-rescaled Sobolev `L^∞` interpolation bound**: for `finrank ℝ E < 2 * s`, there is `C > 0`
such that for all `0 < ε ≤ 1`, all `u ∈ H^s(E, F)`, and all `x ∈ E`,
`‖besselToC0 hs u x‖ ≤ C * (ε^{-n/2} ‖ι u‖_{H^0} + ε^{s - n/2} ‖u‖_{H^s})`. -/
theorem besselToC0_rescaled_norm_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (u : H^{s}(E, F)) (x : E),
      ‖besselToC0 hs u x‖ ≤
        C * (ε ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              ‖BesselPotentialSpace.inclusion
                (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s) u‖ +
            ε ^ (s - (Module.finrank ℝ E : ℝ) / 2) * ‖u‖) := by
  have hs0 : (0 : ℝ) < s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  set n : ℕ := Module.finrank ℝ E
  set K_enorm := eLpNorm (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) 2 (volume : Measure E)
  have hK_ne : K_enorm ≠ (⊤ : ℝ≥0∞) := (TauCeti.memLp_rpow_neg_one_add_norm_sq volume hs).ne
  set K : ℝ := K_enorm.toReal
  have hK_nonneg : 0 ≤ K := ENNReal.toReal_nonneg
  set C : ℝ := (K + 1) * (2 : ℝ) ^ (s / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun ε hε hε1 u x ↦ ?_⟩
  have hsch : ∀ φ : 𝓢(E, F),
      ‖besselToC0 hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) x‖ ≤
        C * (ε ^ (-(n : ℝ) / 2) *
              ‖BesselPotentialSpace.inclusion hs0.le
                (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)‖ +
            ε ^ (s - (n : ℝ) / 2) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖) := by
    intro φ
    rw [besselToC0_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    -- `φ x = 𝓕⁻ (𝓕 φ) x`, so `‖φ x‖ ≤ ∫ ξ, ‖𝓕 φ ξ‖`.
    have hφ_le_L1 : ‖φ x‖ ≤ ∫ ξ : E, ‖𝓕 φ ξ‖ := by
      have h1 : φ x = 𝓕⁻ (fun ξ : E ↦ 𝓕 φ ξ) x := by
        have hinv := congrFun (Continuous.fourierInv_fourier_eq φ.continuous
          (φ.integrable (μ := volume))
          (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable)) x
        rw [← SchwartzMap.fourier_coe] at hinv
        exact hinv.symm
      rw [h1, Real.fourierInv_eq_fourier_comp_neg]
      refine (Real.norm_fourier_le_integral_norm _ x).trans_eq ?_
      exact integral_neg_eq_self (fun ξ : E ↦ ‖𝓕 φ ξ‖) volume
    -- Weighted Cauchy–Schwarz with `w_ε(ξ) = (1 + (ε ‖ξ‖)^2)^{s/2}`.
    let w : E → ℝ := fun ξ ↦ (1 + (ε * ‖ξ‖) ^ 2) ^ (s / 2)
    let winv : E → ℝ := fun ξ ↦ (1 + (ε * ‖ξ‖) ^ 2) ^ (-s / 2)
    have hw_pos : ∀ ξ : E, 0 < w ξ := fun ξ ↦ by positivity
    have hwinv_mul : ∀ ξ : E, winv ξ * (w ξ * ‖𝓕 φ ξ‖) = ‖𝓕 φ ξ‖ := fun ξ ↦ by
      dsimp only [winv, w]
      rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (ε * ‖ξ‖) ^ 2),
        show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have hwinv_sq : ∀ ξ : E, (winv ξ) ^ 2 = (1 + ‖ε • ξ‖ ^ 2) ^ (-s) := fun ξ ↦ by
      dsimp only [winv]
      rw [norm_smul, Real.norm_of_nonneg hε.le, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + (ε * ‖ξ‖) ^ 2)]
      congr 1; push_cast; ring
    have hK_int : Integrable (fun ζ : E ↦ (1 + ‖ζ‖ ^ 2) ^ (-s)) (volume : Measure E) := by
      have hmem := TauCeti.memLp_rpow_neg_one_add_norm_sq (V := E) (volume : Measure E) hs
      have hsq := hmem.integrable_sq
      refine hsq.congr (.of_forall fun ζ ↦ ?_)
      dsimp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ζ‖ ^ 2)]
      congr 1; push_cast; ring
    have hK_eq : ∫ ζ : E, (1 + ‖ζ‖ ^ 2) ^ (-s) = K ^ 2 := by
      have hmem := TauCeti.memLp_rpow_neg_one_add_norm_sq (V := E) (volume : Measure E) hs
      have h2 := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      have heq_pos : ∀ ζ : E, ‖(1 + ‖ζ‖ ^ 2) ^ (-s / 2)‖ ^ (2 : ℝ) = (1 + ‖ζ‖ ^ 2) ^ (-s) := by
        intro ζ
        rw [Real.norm_of_nonneg (by positivity),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ζ‖ ^ 2)]
        congr 1; ring
      simp only [ENNReal.toReal_ofNat] at h2
      simp_rw [heq_pos] at h2
      have hK_sq : K ^ 2 = (K_enorm.toReal) ^ 2 := rfl
      rw [hK_sq, show K_enorm = eLpNorm (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) 2 volume from rfl,
        h2]
      have hnonneg : 0 ≤ ∫ ζ : E, (1 + ‖ζ‖ ^ 2) ^ (-s) :=
        integral_nonneg fun _ ↦ by positivity
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnonneg]
      norm_num
    have hwinv_mem : MemLp winv 2 (volume : Measure E) := by
      have hcont : Continuous winv := by
        dsimp only [winv]
        exact (continuous_const.add ((continuous_const.mul continuous_norm).pow 2)).rpow_const
          fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + (ε * ‖ξ‖) ^ 2).ne'
      refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
      simp_rw [hwinv_sq]
      exact hK_int.comp_smul hε.ne'
    have hwinv_int : ∫ ξ : E, (winv ξ) ^ 2 = (ε ^ n)⁻¹ * K ^ 2 := by
      simp_rw [hwinv_sq]
      rw [Measure.integral_comp_smul_of_nonneg (volume : Measure E)
        (fun ζ : E ↦ (1 + ‖ζ‖ ^ 2) ^ (-s)) ε (hR := hε.le), smul_eq_mul, hK_eq]
    have hw_bound : ∀ ξ : E,
        (w ξ * ‖𝓕 φ ξ‖) ^ 2 ≤
          2 ^ s * (‖𝓕 φ ξ‖ ^ 2 + ε ^ (2 * s) * ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 φ ξ‖ ^ 2)) := by
      intro ξ
      rw [mul_pow]
      have hws : (w ξ) ^ 2 = (1 + (ε * ‖ξ‖) ^ 2) ^ s := by
        dsimp only [w]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + (ε * ‖ξ‖) ^ 2)]
        congr 1; push_cast; ring
      rw [hws]
      have hpt : (1 + (ε * ‖ξ‖) ^ 2) ^ s ≤ 2 ^ s * (1 + ε ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s) := by
        by_cases hsmall : ε * ‖ξ‖ ≤ 1
        · have hnn0 : 0 ≤ ε * ‖ξ‖ := by positivity
          have h1 : 1 + (ε * ‖ξ‖) ^ 2 ≤ 2 := by nlinarith
          have h2 : (1 + (ε * ‖ξ‖) ^ 2) ^ s ≤ 2 ^ s :=
            Real.rpow_le_rpow (by positivity) h1 hs0.le
          have h3 : 0 ≤ ε ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by positivity
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s]
        · push Not at hsmall
          have h1 : 1 + (ε * ‖ξ‖) ^ 2 ≤ 2 * (ε ^ 2 * (1 + ‖ξ‖ ^ 2)) := by
            nlinarith [sq_nonneg (ε * ‖ξ‖), sq_nonneg ε]
          have h2 : (1 + (ε * ‖ξ‖) ^ 2) ^ s ≤ (2 * (ε ^ 2 * (1 + ‖ξ‖ ^ 2))) ^ s :=
            Real.rpow_le_rpow (by positivity) h1 hs0.le
          have h3 : (2 * (ε ^ 2 * (1 + ‖ξ‖ ^ 2))) ^ s =
              2 ^ s * (ε ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s) := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
            simp only [Nat.cast_ofNat]
          rw [h3] at h2
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s]
      have hnn : 0 ≤ ‖𝓕 φ ξ‖ ^ 2 := sq_nonneg _
      nlinarith
    have hL2_0 : Integrable (fun ξ : E ↦ ‖𝓕 φ ξ‖ ^ 2) volume :=
      ((𝓕 φ).memLp 2 volume).norm.integrable_sq
    have hL2_s_mem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s φ 2
    have hL2_s : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 φ ξ‖ ^ 2) volume := by
      refine hL2_s_mem.norm.integrable_sq.congr (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
      congr 2; push_cast; ring
    have hw_mem : MemLp (fun ξ : E ↦ w ξ * ‖𝓕 φ ξ‖) 2 volume := by
      have hcont : Continuous fun ξ : E ↦ w ξ * ‖𝓕 φ ξ‖ :=
        ((continuous_const.add ((continuous_const.mul continuous_norm).pow 2)).rpow_const
          fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + (ε * ‖ξ‖) ^ 2).ne').mul
          (𝓕 φ).continuous.norm
      refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
      refine ((hL2_0.add (hL2_s.const_mul (ε ^ (2 * s)))).const_mul (2 ^ s)).mono'
        (hcont.pow 2).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hw_bound ξ
    have hcs : ∫ ξ : E, ‖𝓕 φ ξ‖ ≤
        Real.sqrt (∫ ξ : E, (winv ξ) ^ 2) * Real.sqrt (∫ ξ : E, (w ξ * ‖𝓕 φ ξ‖) ^ 2) := by
      have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        (f := winv) (g := fun ξ : E ↦ w ξ * ‖𝓕 φ ξ‖)
        (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
        (.of_forall fun ξ ↦ Real.rpow_nonneg (by positivity) _)
        (.of_forall fun ξ ↦ mul_nonneg (hw_pos ξ).le (norm_nonneg _))
        (by simpa using hwinv_mem) (by simpa using hw_mem)
      simp_rw [hwinv_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] at h
      exact h
    have hnorm0_sq : ∫ ξ : E, ‖𝓕 φ ξ‖ ^ 2 =
        ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ ^ 2 := by
      rw [SchwartzMap.norm_toBesselPotentialSpaceCLM 0 φ]
      have hmem0 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier 0 φ 2
      have h2 := hmem0.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      simp only [zero_div, Real.rpow_zero, Complex.ofReal_one, one_smul, ENNReal.toReal_ofNat,
        Real.rpow_two] at h2 ⊢
      have hnn0 : 0 ≤ ∫ ξ : E, ‖𝓕 φ ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      rw [h2, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn0 _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnn0]
      norm_num
    have hnorms_sq : ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 φ ξ‖ ^ 2 =
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ ^ 2 := by
      rw [SchwartzMap.norm_toBesselPotentialSpaceCLM s φ]
      have h2 := hL2_s_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      simp only [ENNReal.toReal_ofNat] at h2
      have hpt : ∀ ξ : E,
          ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 φ ξ‖ ^ (2 : ℝ) =
            (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 φ ξ‖ ^ 2 := fun ξ ↦ by
        rw [Real.rpow_two, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
        congr 2; push_cast; ring
      simp_rw [hpt] at h2
      have hnns : 0 ≤ ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 φ ξ‖ ^ 2 :=
        integral_nonneg fun _ ↦ by positivity
      rw [h2, ENNReal.toReal_ofReal (Real.rpow_nonneg hnns _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnns]
      norm_num
    have hfac1 : Real.sqrt (∫ ξ : E, (winv ξ) ^ 2) ≤ (K + 1) * ε ^ (-(n : ℝ) / 2) := by
      rw [hwinv_int, Real.sqrt_mul (by positivity), Real.sqrt_sq hK_nonneg,
        Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_natCast ε n,
        ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le]
      have hexp : (n : ℝ) * (-1 : ℝ) * (1 / 2 : ℝ) = -(n : ℝ) / 2 := by ring
      rw [hexp, mul_comm]
      have hpos : 0 ≤ ε ^ (-(n : ℝ) / 2) := Real.rpow_nonneg hε.le _
      nlinarith
    have hfac2 : Real.sqrt (∫ ξ : E, (w ξ * ‖𝓕 φ ξ‖) ^ 2) ≤
        2 ^ (s / 2) * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ +
          ε ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖) := by
      have hint_le : ∫ ξ : E, (w ξ * ‖𝓕 φ ξ‖) ^ 2 ≤
          2 ^ s * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ ^ 2 +
            (ε ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖) ^ 2) := by
        have h1 := integral_mono hw_mem.integrable_sq
          ((hL2_0.add (hL2_s.const_mul (ε ^ (2 * s)))).const_mul (2 ^ s)) hw_bound
        simp only [Pi.add_apply] at h1
        rw [integral_const_mul, integral_add hL2_0 (hL2_s.const_mul _), integral_const_mul,
          hnorm0_sq, hnorms_sq] at h1
        have hpow : ε ^ (2 * s) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ ^ 2 =
            (ε ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (ε ^ s) 2, ← Real.rpow_mul hε.le]
          congr 2; push_cast; ring
        rwa [hpow] at h1
      have hsq_le : Real.sqrt (∫ ξ : E, (w ξ * ‖𝓕 φ ξ‖) ^ 2) ≤
          Real.sqrt (2 ^ s) * Real.sqrt (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ ^ 2 +
            (ε ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖) ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hint_le
      have h2s : Real.sqrt (2 ^ s) = 2 ^ (s / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have hadd_sq : Real.sqrt (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ ^ 2 +
            (ε ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖) ^ 2) ≤
          ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ +
            ε ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ := by
        have ha : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ := norm_nonneg _
        have hb : 0 ≤ ε ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ := by positivity
        refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
        nlinarith
      rw [h2s] at hsq_le
      exact hsq_le.trans (mul_le_mul_of_nonneg_left hadd_sq (by positivity))
    calc ‖φ x‖ ≤ ∫ ξ : E, ‖𝓕 φ ξ‖ := hφ_le_L1
      _ ≤ Real.sqrt (∫ ξ : E, (winv ξ) ^ 2) * Real.sqrt (∫ ξ : E, (w ξ * ‖𝓕 φ ξ‖) ^ 2) := hcs
      _ ≤ ((K + 1) * ε ^ (-(n : ℝ) / 2)) *
            (2 ^ (s / 2) * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ +
              ε ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖)) :=
          mul_le_mul hfac1 hfac2 (Real.sqrt_nonneg _) (by positivity)
      _ = C * (ε ^ (-(n : ℝ) / 2) * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ +
            ε ^ (s - (n : ℝ) / 2) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖) := by
          dsimp only [C]
          have hmul : ε ^ (-(n : ℝ) / 2) * ε ^ s = ε ^ (s - (n : ℝ) / 2) := by
            rw [← Real.rpow_add hε]
            congr 1; ring
          calc ((K + 1) * ε ^ (-(n : ℝ) / 2)) *
                (2 ^ (s / 2) * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ +
                  ε ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖))
              = (K + 1) * 2 ^ (s / 2) *
                  (ε ^ (-(n : ℝ) / 2) * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ +
                    (ε ^ (-(n : ℝ) / 2) * ε ^ s) *
                      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖) := by ring
            _ = _ := by rw [hmul]
  -- Extend from Schwartz functions to all `u ∈ H^s(E, F)` by density.
  have hcl : IsClosed {v : H^{s}(E, F) |
      ‖besselToC0 hs v x‖ ≤
        C * (ε ^ (-(n : ℝ) / 2) * ‖BesselPotentialSpace.inclusion hs0.le v‖ +
          ε ^ (s - (n : ℝ) / 2) * ‖v‖)} := by
    refine isClosed_le ((c0EvalCLM x ∘L besselToC0 hs).continuous.norm) ?_
    exact continuous_const.mul
      ((continuous_const.mul (BesselPotentialSpace.inclusion hs0.le).continuous.norm).add
        (continuous_const.mul continuous_norm))
  have hsub : range (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := F) s 2) ⊆
      {v : H^{s}(E, F) |
        ‖besselToC0 hs v x‖ ≤
          C * (ε ^ (-(n : ℝ) / 2) * ‖BesselPotentialSpace.inclusion hs0.le v‖ +
            ε ^ (s - (n : ℝ) / 2) * ‖v‖)} := by
    rintro _ ⟨φ, rfl⟩
    exact hsch φ
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := F) s
    (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
  exact (hdense.closure_eq ▸ closure_minimal hsub hcl) (Set.mem_univ u)

end BesselC0

/-! ### 2. Pointwise Chart Evaluation and Hilbert–Schmidt Criterion on `GlobalSobolev` -/

section GlobalEvalHS

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Pointwise evaluation of the `i`-th weighted chart slot of `u ∈ GlobalSobolev O k` at `y`. -/
def evChart (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) :
    GlobalSobolev O k →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  c0EvalCLM y ∘L besselToC0 hk ∘L
    chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k i ∘L
    (GlobalSobolev O k).subtypeL

/-- Pointwise evaluation of the `i`-th `η`-recovered unweighted chart slot of `u` at `y`. -/
def evRecover (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) :
    GlobalSobolev O k →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  c0EvalCLM y ∘L besselToC0 hk ∘L chartRecoverEta O i k ∘L (GlobalSobolev O k).subtypeL

theorem evChart_eq_chartWeight_smul_evRecover (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) (u : GlobalSobolev O k) :
    evChart O hk i y u = ((A.chartWeight i y : ℝ) : ℂ) • evRecover O hk i y u := by
  dsimp only [evChart, evRecover]
  simp only [comp_apply, c0EvalCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    chartProjCLM_apply]
  rw [← smulLeftCLM_chartWeight_chartRecoverEta O i k u, besselToC0_smulLeftCLM,
    chartWeightSchwartz_apply]

theorem evChart_eq_zero_of_notMem_closedBall (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∉ closedBall 0 (A.radius i)) (u : GlobalSobolev O k) :
    evChart O hk i y u = 0 := by
  rw [evChart_eq_chartWeight_smul_evRecover]
  have hw0 : A.chartWeight i y = 0 := by
    by_contra hne
    exact hy (ball_subset_closedBall (A.tsupport_chartWeight_subset i (subset_tsupport _ hne)))
  rw [hw0, Complex.ofReal_zero, zero_smul]

theorem evChart_chartEmbedGlobal (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E))
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    evChart O hk i y (chartEmbedGlobal O k s) = chartEmbed O s i y := by
  dsimp only [evChart]
  simp only [comp_apply, c0EvalCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    chartEmbedGlobal_coe, chartEmbedSobolev_apply, chartProjCLM_apply,
    chartSchwartzToSobolev_apply_ofLp, besselToC0_toBesselPotentialSpaceCLM]

theorem evRecover_chartEmbedGlobal (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E))
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    evRecover O hk i y (chartEmbedGlobal O k s) =
      chartPullSchwartz O i (A.η i) (tsupport_η_subset_dom A i) s y := by
  dsimp only [evRecover]
  simp only [comp_apply, c0EvalCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    chartEmbedGlobal_coe, chartRecoverEta_chartEmbedSobolev, besselToC0_toBesselPotentialSpaceCLM]

theorem evChart_globalInclusion (O : OrthoFrame A F V) {k₁ k₂ : ℤ}
    (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k₁ : ℝ))
    (h : k₁ ≤ k₂) (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E))
    (u : GlobalSobolev O k₂) :
    evChart O hk₁ i y (globalInclusion O h u) =
      evChart O (lt_of_lt_of_le hk₁ (by exact_mod_cast (mul_le_mul_of_nonneg_left h (by norm_num))))
        i y u := by
  dsimp only [evChart]
  simp only [comp_apply, c0EvalCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    globalInclusion_coe, chartProjCLM_apply, chartInclusion_apply_ofLp]
  exact congrArg (fun g : C₀(_, _) ↦ g y)
    (besselToC0_inclusion hk₁ (Int.cast_le.mpr h) (u.1.ofLp i))

theorem evRecover_globalInclusion (O : OrthoFrame A F V) {k₁ k₂ : ℤ}
    (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k₁ : ℝ))
    (h : k₁ ≤ k₂) (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E))
    (u : GlobalSobolev O k₂) :
    evRecover O hk₁ i y (globalInclusion O h u) =
      evRecover O
        (lt_of_lt_of_le hk₁ (by exact_mod_cast (mul_le_mul_of_nonneg_left h (by norm_num))))
        i y u := by
  dsimp only [evRecover]
  simp only [comp_apply, c0EvalCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    globalInclusion_coe]
  have hcomm := congrArg (fun T ↦ T u.1) (inclusion_comp_chartRecoverEta O i h)
  simp only [comp_apply] at hcomm
  rw [← hcomm]
  exact congrArg (fun g : C₀(_, _) ↦ g y)
    (besselToC0_inclusion hk₁ (Int.cast_le.mpr h) (chartRecoverEta O i k₂ u.1))

theorem continuous_evChart (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (u : GlobalSobolev O k) :
    Continuous fun y ↦ evChart O hk i y u :=
  (besselToC0 hk (u.1.ofLp i)).continuous

theorem continuous_evRecover (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (u : GlobalSobolev O k) :
    Continuous fun y ↦ evRecover O hk i y u :=
  (besselToC0 hk (chartRecoverEta O i k u.1)).continuous

theorem exists_norm_evChart_le (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)),
      ‖evChart O hk i y‖ ≤ C := by
  refine ⟨‖besselToC0 (E := CoordinateSpace (Module.finrank ℝ E))
      (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) hk‖, norm_nonneg _, fun i y ↦ ?_⟩
  refine opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  dsimp only [evChart]
  simp only [comp_apply, c0EvalCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    chartProjCLM_apply]
  calc ‖besselToC0 hk (u.1.ofLp i) y‖
      ≤ ‖besselToC0 hk (u.1.ofLp i)‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact (besselToC0 hk (u.1.ofLp i)).toBCF.norm_coe_le_norm y
    _ ≤ ‖besselToC0 hk‖ * ‖u.1.ofLp i‖ := le_opNorm _ _
    _ ≤ ‖besselToC0 hk‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.1 i) (norm_nonneg _)

theorem exists_norm_evRecover_le (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)),
      ‖evRecover O hk i y‖ ≤ C := by
  let C : ℝ := ∑ i : Fin A.m, ‖besselToC0 (E := CoordinateSpace (Module.finrank ℝ E))
      (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) hk‖ * ‖chartRecoverEta O i k‖ *
        ‖(GlobalSobolev O k).subtypeL‖
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C, hC0, fun i y ↦ ?_⟩
  have hterm : ‖evRecover O hk i y‖ ≤
      ‖besselToC0 (E := CoordinateSpace (Module.finrank ℝ E))
        (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) hk‖ *
        ‖chartRecoverEta O i k‖ * ‖(GlobalSobolev O k).subtypeL‖ := by
    dsimp only [evRecover]
    calc ‖c0EvalCLM y ∘L besselToC0 hk ∘L chartRecoverEta O i k ∘L (GlobalSobolev O k).subtypeL‖
        ≤ ‖c0EvalCLM (E := CoordinateSpace (Module.finrank ℝ E))
            (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) y‖ *
            ‖besselToC0 hk ∘L chartRecoverEta O i k ∘L (GlobalSobolev O k).subtypeL‖ :=
          opNorm_comp_le _ _
      _ ≤ 1 * (‖besselToC0 hk‖ * ‖chartRecoverEta O i k ∘L (GlobalSobolev O k).subtypeL‖) :=
          mul_le_mul (norm_c0EvalCLM_le y) (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖besselToC0 hk‖ * (‖chartRecoverEta O i k‖ * ‖(GlobalSobolev O k).subtypeL‖)) := by
          gcongr
          exact opNorm_comp_le _ _
      _ = _ := by ring
  dsimp only [C]
  exact hterm.trans (Finset.single_le_sum
    (f := fun j : Fin A.m ↦
      ‖besselToC0 (E := CoordinateSpace (Module.finrank ℝ E))
        (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) hk‖ *
        ‖chartRecoverEta O j k‖ * ‖(GlobalSobolev O k).subtypeL‖)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i))

theorem toLp_ae_eq_evChart (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (hk0 : (0 : ℤ) ≤ k) (i : Fin A.m) (u : GlobalSobolev O k) :
    (((BesselPotentialSpace.inclusion (Int.cast_le.mpr hk0) (u.1.ofLp i)).toLp :
      CoordinateSpace (Module.finrank ℝ E) →
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) =ᵐ[volume]
      fun y ↦ evChart O hk i y u := by
  have hev : (fun y ↦ evChart O hk i y u) = besselToC0 hk (u.1.ofLp i) :=
    funext fun y ↦ by dsimp only [evChart]; simp
  rw [hev]
  exact toLp_ae_eq_besselToC0_int hk hk0 (u.1.ofLp i)

/-- `L²` inner product of `globalInclusion O _ u` and `globalInclusion O _ v` via chart integrals
of `evChart`. -/
theorem inner_globalInclusion_eq_sum_integral (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (u v : GlobalSobolev O k) :
    inner ℂ (globalInclusion O (by
        have h0 : (0 : ℝ) ≤ (k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ)
            (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
        exact_mod_cast h0 : (0 : ℤ) ≤ k) u)
      (globalInclusion O (by
        have h0 : (0 : ℝ) ≤ (k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ)
            (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
        exact_mod_cast h0 : (0 : ℤ) ≤ k) v) =
      ∑ i : Fin A.m, ∫ y in closedBall 0 (A.radius i),
        inner ℂ (evChart O hk i y u) (evChart O hk i y v) := by
  have hk0 : (0 : ℤ) ≤ k := by
    have h0 : (0 : ℝ) ≤ (k : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ)
        (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
    exact_mod_cast h0
  change inner ℂ (globalInclusion O hk0 u).1 (globalInclusion O hk0 v).1 = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [globalInclusion_coe, globalInclusion_coe, chartInclusion_apply_ofLp,
    chartInclusion_apply_ofLp,
    ← (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace (Module.finrank ℝ E))
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ((0 : ℤ) : ℝ) 2).inner_map_map,
    BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply, L2.inner_def]
  have hae_u := toLp_ae_eq_evChart O hk hk0 i u
  have hae_v := toLp_ae_eq_evChart O hk hk0 i v
  have hint_eq :
      (∫ y, inner ℂ ((BesselPotentialSpace.inclusion (Int.cast_le.mpr hk0) (u.1.ofLp i)).toLp y)
          ((BesselPotentialSpace.inclusion (Int.cast_le.mpr hk0) (v.1.ofLp i)).toLp y)) =
        ∫ y, inner ℂ (evChart O hk i y u) (evChart O hk i y v) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_u, hae_v] with y hyu hyv
    rw [hyu, hyv]
  rw [hint_eq]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  rw [evChart_eq_zero_of_notMem_closedBall O hk i hy u, inner_zero_left]

theorem norm_sq_globalInclusion_eq_sum_integral (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (u : GlobalSobolev O k) :
    ‖globalInclusion O (by
        have h0 : (0 : ℝ) ≤ (k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ)
            (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
        exact_mod_cast h0 : (0 : ℤ) ≤ k) u‖ ^ 2 =
      ∑ i : Fin A.m, ∫ y in closedBall 0 (A.radius i), ‖evChart O hk i y u‖ ^ 2 := by
  have h := congrArg Complex.re (inner_globalInclusion_eq_sum_integral O hk u u)
  rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re,
    RCLike.re_eq_complex_re, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RCLike.re_eq_complex_re, ← integral_re]
  · refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
  · exact ((continuous_evChart O hk i u).inner
      (continuous_evChart O hk i u)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)

/-- **Hilbert–Schmidt criterion**: any bounded linear operator `T : H' →L[ℂ] GlobalSobolev O k`
with `finrank ℝ E < 2 * k` becomes Hilbert–Schmidt after composing with
`globalInclusion O (0 ≤ k)`. -/
theorem isHilbertSchmidt_of_comp_globalInclusion {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (T : H' →L[ℂ] GlobalSobolev O k) :
    (globalInclusion O (by
        have h0 : (0 : ℝ) ≤ (k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ)
            (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
        exact_mod_cast h0 : (0 : ℤ) ≤ k) ∘L T).IsHilbertSchmidt := by
  have hk0 : (0 : ℤ) ≤ k := by
    have h0 : (0 : ℝ) ≤ (k : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ)
        (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
    exact_mod_cast h0
  let S : H' →L[ℂ] GlobalSobolev O 0 := globalInclusion O hk0 ∘L T
  let b := (exists_hilbertBasis ℂ H').choose_spec.choose
  obtain ⟨C, hC0, hC⟩ := exists_norm_evChart_le O hk
  let M : ℝ := (Module.finrank ℝ F : ℝ) * (C * ‖T‖) ^ 2
  let B : ℝ := ∑ i : Fin A.m, (volume (closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
    (A.radius i))).toReal * M
  have hfin_le : ∀ s : Finset (exists_hilbertBasis ℂ H').choose,
      ∑ m ∈ s, ‖S (b m)‖ ^ 2 ≤ B := by
    intro s
    have hexpand : ∀ m, ‖S (b m)‖ ^ 2 =
        ∑ i : Fin A.m, ∫ y in closedBall 0 (A.radius i), ‖evChart O hk i y (T (b m))‖ ^ 2 :=
      fun m ↦ norm_sq_globalInclusion_eq_sum_integral O hk (T (b m))
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint_m : ∀ m ∈ s, IntegrableOn (fun y ↦ ‖evChart O hk i y (T (b m))‖ ^ 2)
        (closedBall 0 (A.radius i)) volume := fun m _ ↦
      ((continuous_evChart O hk i (T (b m))).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    rw [← integral_finsetSum s hint_m]
    have hpt : ∀ y, ∑ m ∈ s, ‖evChart O hk i y (T (b m))‖ ^ 2 ≤ M := by
      intro y
      let e := EuclideanSpace.basisFun (Fin (Module.finrank ℝ F)) ℂ
      have hvec : ∀ m, ‖evChart O hk i y (T (b m))‖ ^ 2 =
          ∑ a : Fin (Module.finrank ℝ F),
            ‖inner ℂ (b m) ((evChart O hk i y ∘L T).adjoint (e a))‖ ^ 2 := by
        intro m
        rw [← e.sum_sq_norm_inner_right (evChart O hk i y (T (b m)))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← comp_apply (evChart O hk i y) T (b m), ← adjoint_inner_left, norm_inner_symm]
      simp_rw [hvec]
      rw [Finset.sum_comm]
      have hcoord : ∀ a : Fin (Module.finrank ℝ F),
          ∑ m ∈ s, ‖inner ℂ (b m) ((evChart O hk i y ∘L T).adjoint (e a))‖ ^ 2 ≤ (C * ‖T‖) ^ 2 := by
        intro a
        have hbess := b.orthonormal.sum_inner_products_le (s := s)
          ((evChart O hk i y ∘L T).adjoint (e a))
        have hnorm : ‖(evChart O hk i y ∘L T).adjoint (e a)‖ ≤ C * ‖T‖ := by
          calc ‖(evChart O hk i y ∘L T).adjoint (e a)‖
              ≤ ‖(evChart O hk i y ∘L T).adjoint‖ * ‖e a‖ := le_opNorm _ _
            _ = ‖evChart O hk i y ∘L T‖ * 1 := by
                rw [LinearIsometryEquiv.norm_map, e.orthonormal.1 a]
            _ ≤ (‖evChart O hk i y‖ * ‖T‖) * 1 :=
                mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) zero_le_one
            _ ≤ C * ‖T‖ := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (hC i y) (norm_nonneg T)
        exact hbess.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      calc ∑ a : Fin (Module.finrank ℝ F),
            ∑ m ∈ s, ‖inner ℂ (b m) ((evChart O hk i y ∘L T).adjoint (e a))‖ ^ 2
          ≤ ∑ _a : Fin (Module.finrank ℝ F), (C * ‖T‖) ^ 2 := Finset.sum_le_sum fun a _ ↦ hcoord a
        _ = M := by simp [M]
    have hvol_lt :
        volume (closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i)) < (⊤ : ℝ≥0∞) :=
      measure_closedBall_lt_top
    calc ∫ y in closedBall 0 (A.radius i), ∑ m ∈ s, ‖evChart O hk i y (T (b m))‖ ^ 2
        ≤ ∫ _y in closedBall 0 (A.radius i), M :=
          setIntegral_mono_on (integrable_finsetSum s hint_m)
            (integrableOn_const hvol_lt.ne) measurableSet_closedBall fun y _ ↦ hpt y
      _ = (volume (closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
            (A.radius i))).toReal * M := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hsumm : Summable fun m ↦ ‖S (b m)‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  rw [isHilbertSchmidt_iff]
  exact (S.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr hsumm

end GlobalEvalHS

end

end TauCeti
