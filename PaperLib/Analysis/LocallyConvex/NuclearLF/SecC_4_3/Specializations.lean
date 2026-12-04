module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.IntegrabilityCriteria
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.PointwiseConvergence
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Specializations to Banach Spaces, Hilbert Spaces, and Strong Operator Topology (Remark C.4.3.13)

This module proves quasi-completeness of `E →Lₚₜ[ℂ] F` (`PointwiseConvergenceCLM`, i.e., bounded
operators endowed with the strong operator topology) whenever `E` and `F` are complex Banach spaces,
bridges `pettisIntegralComplex` with Bochner integration on complex Banach spaces, specializes
Theorem C.4.3.5, Lemma C.4.3.9, and Lemma C.4.3.12 to Hilbert spaces `H`, `H →L[ℂ] H`, and
`H →Lₚₜ[ℂ] H` (Remark C.4.3.13), and provides concrete intended-domain non-vacuity witnesses.

## Main results

* `PointwiseConvergenceCLM.instQuasiCompleteSpace`: for complex Banach spaces `E` and `F`,
  `E →Lₚₜ[ℂ] F` is `QuasiCompleteSpace ℂ (E →Lₚₜ[ℂ] F)` (via the Uniform Boundedness Principle).
* `MeasureTheory.isPettisIntegrableComplex_of_integrable_banach` and
  `MeasureTheory.pettisIntegralComplex_eq_bochner_rnDeriv`: on a complex Banach space `E`,
  a `μ.variation`-integrable map `f : X → E` is Pettis `μ`-integrable and its Pettis integral
  equals the Bochner integral `∫ x, VectorMeasure.scalarRNDeriv μ μ.variation x • f x ∂μ.variation`.
* `MeasureTheory.pettisIntegralComplex_eq_bochner_of_positiveMeasure`: for a finite positive
  measure `ν` viewed as a complex measure, `pettisIntegralComplex` coincides with the Bochner
  integral `∫ x, f x ∂ν`.
* `MeasureTheory.isPettisIntegrableComplex_hilbert_of_continuous_norm_integrable`,
  `MeasureTheory.isPettisIntegrableComplex_opNorm_of_continuous_norm_integrable`,
  `MeasureTheory.isPettisIntegrableComplex_sot_of_continuous_pointwise_integrable`,
  `MeasureTheory.isPettisIntegrableComplex_sot_of_continuous_bdd`,
  `MeasureTheory.apply_pettisIntegralComplex_sot`,
  `MeasureTheory.norm_apply_pettisIntegralComplex_sot_le`, and
  `MeasureTheory.tendsto_pettisIntegralComplex_sot_of_tendstoUniformly`: Remark C.4.3.13
  specializations to `H`, `H →L[ℂ] H`, and `H →Lₚₜ[ℂ] H`.
* `MeasureTheory.example_sot_pettisIntegral_euclidean`: concrete non-vacuity witness on
  `H = EuclideanSpace ℂ (Fin 2)` and `X = Set.Icc (0 : ℝ) 1` with a nontrivial continuous operator
  family in `H →Lₚₜ[ℂ] H`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal Pointwise

/-! ### Quasi-Completeness of `E →Lₚₜ[ℂ] F` via Banach–Steinhaus (Remark C.4.3.13) -/

namespace PointwiseConvergenceCLM

section QuasiComplete

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Unwrap an element of `E →Lₚₜ[ℂ] F` to its underlying bounded linear operator `E →L[ℂ] F`. -/
abbrev toCLM (T : E →Lₚₜ[ℂ] F) : E →L[ℂ] F :=
  (UniformConvergenceCLM.ofFun (RingHom.id ℂ) F _).symm T

omit [CompleteSpace E] [CompleteSpace F] in
@[simp, grind =]
theorem toCLM_apply (T : E →Lₚₜ[ℂ] F) (x : E) : toCLM T x = T x := rfl

omit [CompleteSpace F] in
/-- Every von Neumann bounded subset of `E →Lₚₜ[ℂ] F` (for Banach `E`) is uniformly bounded in
operator norm by the Uniform Boundedness Principle (`banach_steinhaus`). -/
theorem exists_norm_le_of_isVonNBounded {s : Set (E →Lₚₜ[ℂ] F)}
    (hs : Bornology.IsVonNBounded ℂ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ s, ‖toCLM T‖ ≤ C := by
  have hws := PointwiseConvergenceCLM.withSeminorms (σ := RingHom.id ℂ) (E := E) (F := F)
  have hpt : ∀ x : E, ∃ r : ℝ, ∀ T : s, ‖toCLM T.1 x‖ ≤ r := fun x ↦ by
    obtain ⟨r, _, hr⟩ := (hws.isVonNBounded_iff_seminorm_bounded.mp hs) x
    exact ⟨r, fun T ↦ (hr T.1 T.2).le⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun T : s ↦ toCLM T.1) hpt
  refine ⟨max C 0, le_max_right _ _, fun T hT ↦ (hC ⟨T, hT⟩).trans (le_max_left _ _)⟩

/-- **Quasi-completeness of the strong operator topology (Remark C.4.3.13)**:
if `E` and `F` are complex Banach spaces, then `E →Lₚₜ[ℂ] F` (bounded linear operators endowed
with the topology of pointwise convergence) is a `QuasiCompleteSpace ℂ (E →Lₚₜ[ℂ] F)`. -/
instance instQuasiCompleteSpace : QuasiCompleteSpace ℂ (E →Lₚₜ[ℂ] F) where
  quasiComplete := by
    intro s hs_bdd hs_closed l hl hls
    obtain ⟨C, _, hC⟩ := exists_norm_le_of_isVonNBounded hs_bdd
    have hl_ne : l.NeBot := hl.1
    -- For each `x : E`, evaluation at `x` maps `l` to a Cauchy filter in the complete space `F`.
    have heval_cauchy : ∀ x : E, Cauchy (l.map fun T : E →Lₚₜ[ℂ] F ↦ T x) := fun x ↦ by
      have hunif : UniformContinuous (fun T : E →Lₚₜ[ℂ] F ↦ T x) :=
        (Pi.uniformContinuous_proj (fun _ : E ↦ F) x).comp
          (PointwiseConvergenceCLM.isUniformEmbedding_coeFn (RingHom.id ℂ) E F).uniformContinuous
      exact hl.map hunif
    choose lim hlim using fun x : E ↦ CompleteSpace.complete (heval_cauchy x)
    have htend : ∀ x : E, Tendsto (fun T : E →Lₚₜ[ℂ] F ↦ T x) l (𝓝 (lim x)) := fun x ↦ hlim x
    -- `lim : E → F` is `ℂ`-linear and bounded by `C`.
    have hlim_add : ∀ x y : E, lim (x + y) = lim x + lim y := fun x y ↦ by
      have h1 : Tendsto (fun T : E →Lₚₜ[ℂ] F ↦ T (x + y)) l (𝓝 (lim (x + y))) := htend (x + y)
      have h2 : Tendsto (fun T : E →Lₚₜ[ℂ] F ↦ T x + T y) l (𝓝 (lim x + lim y)) :=
        (htend x).add (htend y)
      have heq : (fun T : E →Lₚₜ[ℂ] F ↦ T (x + y)) = (fun T : E →Lₚₜ[ℂ] F ↦ T x + T y) := by
        ext T
        exact map_add T x y
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hlim_smul : ∀ (c : ℂ) (x : E), lim (c • x) = c • lim x := fun c x ↦ by
      have h1 : Tendsto (fun T : E →Lₚₜ[ℂ] F ↦ T (c • x)) l (𝓝 (lim (c • x))) := htend (c • x)
      have h2 : Tendsto (fun T : E →Lₚₜ[ℂ] F ↦ c • T x) l (𝓝 (c • lim x)) :=
        (htend x).const_smul c
      have heq : (fun T : E →Lₚₜ[ℂ] F ↦ T (c • x)) = (fun T : E →Lₚₜ[ℂ] F ↦ c • T x) := by
        ext T
        exact map_smul T c x
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hlim_norm : ∀ x : E, ‖lim x‖ ≤ C * ‖x‖ := fun x ↦ by
      have hev : ∀ᶠ T : E →Lₚₜ[ℂ] F in l, ‖T x‖ ≤ C * ‖x‖ :=
        Filter.Eventually.mono (le_principal_iff.mp hls) fun T hT ↦
          ((toCLM T).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hC T hT) (norm_nonneg x))
      exact le_of_tendsto (htend x).norm hev
    let L_clm : E →L[ℂ] F :=
      LinearMap.mkContinuous
        { toFun := lim
          map_add' := hlim_add
          map_smul' := hlim_smul }
        C hlim_norm
    let L : E →Lₚₜ[ℂ] F :=
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E F L_clm
    have hL_tendsto : Tendsto (fun T : E →Lₚₜ[ℂ] F ↦ T) l (𝓝 L) := by
      rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
      intro x
      exact htend x
    have hL_mem : L ∈ s := hs_closed.mem_of_tendsto hL_tendsto (le_principal_iff.mp hls)
    exact ⟨L, hL_mem, hL_tendsto⟩

end QuasiComplete

end PointwiseConvergenceCLM

/-! ### Bridge Between Pettis Integration and Bochner Integration on Complex Banach Spaces -/

namespace MeasureTheory

section BanachBochnerBridge

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On a complex Banach space `E`, every `μ.variation`-integrable (Bochner integrable) map
`f : X → E` is Pettis `μ`-integrable, and its Pettis integral equals the Bochner integral
`∫ x, VectorMeasure.scalarRNDeriv μ μ.variation x • f x ∂μ.variation`. -/
theorem isPettisIntegrableComplex_of_integrable_banach {f : X → E} {μ : ComplexMeasure X}
    (hf : Integrable f μ.variation) :
    IsPettisIntegrableComplex f μ := by
  let u : X → ℂ := VectorMeasure.scalarRNDeriv μ μ.variation
  have hu_int : Integrable u μ.variation := VectorMeasure.integrable_scalarRNDeriv μ μ.variation
  have hu_ae : ∀ᵐ x ∂μ.variation, ‖u x‖ = 1 :=
    VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ
  have hdens : μ.variation.withDensityᵥ u = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl
  have huf_int : Integrable (fun x ↦ u x • f x) μ.variation :=
    hf.bdd_smul (C := 1) hu_int.aestronglyMeasurable (hu_ae.mono fun x hx ↦ hx.le)
  have hfw : IsWeaklyIntegrableComplex f μ := fun φ ↦ φ.integrable_comp hf
  refine ⟨hfw, ∫ x, u x • f x ∂μ.variation, algebraicBidualWeak_ext fun φ ↦ ?_⟩
  rw [algebraicBidualEval_evalAlgebraicDual, algebraicBidualEval_algWeakIntegral]
  rw [← φ.integral_comp_comm huf_int]
  have hcomp : (fun x ↦ φ (u x • f x)) = (fun x ↦ φ (f x) * u x) := by
    ext x
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hcomp]
  conv_rhs => rw [← hdens]
  exact (VectorMeasure.integral_mul_withDensityᵥ hu_int).symm

/-- Equality between `pettisIntegralComplex` and the Bochner integral with the polar
Radon–Nikodym phase on a complex Banach space. -/
theorem pettisIntegralComplex_eq_bochner_rnDeriv {f : X → E} {μ : ComplexMeasure X}
    (hf : Integrable f μ.variation) :
    pettisIntegralComplex f μ =
      ∫ x, VectorMeasure.scalarRNDeriv μ μ.variation x • f x ∂μ.variation := by
  let u : X → ℂ := VectorMeasure.scalarRNDeriv μ μ.variation
  have hu_int : Integrable u μ.variation := VectorMeasure.integrable_scalarRNDeriv μ μ.variation
  have hu_ae : ∀ᵐ x ∂μ.variation, ‖u x‖ = 1 :=
    VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ
  have hdens : μ.variation.withDensityᵥ u = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl
  have huf_int : Integrable (fun x ↦ u x • f x) μ.variation :=
    hf.bdd_smul (C := 1) hu_int.aestronglyMeasurable (hu_ae.mono fun x hx ↦ hx.le)
  refine pettisIntegralComplex_eq_of_forall_dual
    (isPettisIntegrableComplex_of_integrable_banach hf) fun φ ↦ ?_
  rw [← φ.integral_comp_comm huf_int]
  have hcomp : (fun x ↦ φ (u x • f x)) = (fun x ↦ φ (f x) * u x) := by
    ext x
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hcomp]
  conv_rhs => rw [← hdens]
  exact (VectorMeasure.integral_mul_withDensityᵥ hu_int).symm

/-- For a finite positive measure `ν` viewed as a complex measure
`scalarMeasureOfReal ν.toSignedMeasure`, a `ν`-Bochner-integrable map `f : X → E` into a complex
Banach space `E` is Pettis integrable and its Pettis integral equals the Bochner integral
`∫ x, f x ∂ν`. -/
theorem pettisIntegralComplex_eq_bochner_of_positiveMeasure {f : X → E} (ν : Measure X)
    [IsFiniteMeasure ν] (hf : Integrable f ν) :
    IsPettisIntegrableComplex f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure) ∧
      pettisIntegralComplex f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure) =
        ∫ x, f x ∂ν := by
  have hvar : (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X).variation =
      ν := by
    rw [VectorMeasure.variation_scalarMeasureOfReal, Measure.variation_toSignedMeasure]
  have hf' : Integrable f
      (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X).variation := by
    rwa [hvar]
  have hpettis := isPettisIntegrableComplex_of_integrable_banach hf'
  refine ⟨hpettis, pettisIntegralComplex_eq_of_forall_dual hpettis fun φ ↦ ?_⟩
  rw [← φ.integral_comp_comm hf]
  have hφ_int : Integrable (fun x ↦ φ (f x)) ν := φ.integrable_comp hf
  have hofReal : ∀ g : X → ℝ, Integrable g ν →
      ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
        VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] =
      (∫ x, g x ∂ν : ℝ) := fun g hg ↦ by
    have hg_v :
        (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
          ComplexMeasure X).Integrable g := by
      rw [VectorMeasure.Integrable, hvar]
      exact hg
    have hre := VectorMeasure.re_integral_ofReal
      (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
      (𝕜 := ℂ) (f := g) hg_v
    have him := VectorMeasure.im_integral_ofReal
      (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
      (𝕜 := ℂ) (f := g) hg_v
    refine Complex.ext ?_ ?_
    · simpa [VectorMeasure.integral_mul_toSignedMeasure] using hre
    · simpa using him
  have heq_f : (fun x ↦ φ (f x)) =
      (fun x ↦ ((φ (f x)).re : ℂ)) + (fun x ↦ Complex.I * ((φ (f x)).im : ℂ)) := by
    ext x
    simp [mul_comm Complex.I, Complex.re_add_im]
  have hre_v : (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X).Integrable
      (fun x ↦ ((φ (f x)).re : ℂ)) := by
    rw [VectorMeasure.Integrable, hvar]
    exact hφ_int.re.ofReal
  have him_v : (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X).Integrable
      (fun x ↦ Complex.I * ((φ (f x)).im : ℂ)) := by
    rw [VectorMeasure.Integrable, hvar]
    exact hφ_int.im.ofReal.const_mul Complex.I
  have hre_boch : (∫ x, φ (f x) ∂ν).re = ∫ x, (φ (f x)).re ∂ν :=
    (Complex.reCLM.integral_comp_comm hφ_int).symm
  have him_boch : (∫ x, φ (f x) ∂ν).im = ∫ x, (φ (f x)).im ∂ν :=
    (Complex.imCLM.integral_comp_comm hφ_int).symm
  conv_rhs => rw [heq_f]
  rw [VectorMeasure.integral_add hre_v him_v,
    VectorMeasure.integral_const_mul _ Complex.I (fun x ↦ ((φ (f x)).im : ℂ)),
    hofReal (fun x ↦ (φ (f x)).re) (by simpa using hφ_int.re),
    hofReal (fun x ↦ (φ (f x)).im) (by simpa using hφ_int.im)]
  refine Complex.ext ?_ ?_
  · simp [hre_boch]
  · simp [him_boch]

end BanachBochnerBridge

/-! ### Remark C.4.3.13: Specializations to Hilbert Spaces, `B(H)`, and `B_SOT(H)` -/

section RemarkC_4_3_13

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Remark C.4.3.13 — Hilbert space specialization of Theorem C.4.3.5**:
a continuous map `f : X → H` into a complex Hilbert space (arbitrary, not necessarily separable)
with `x ↦ ‖f x‖` integrable against `μ.variation` (for a finite complex Radon measure `μ`) is
Pettis `μ`-integrable. -/
theorem isPettisIntegrableComplex_hilbert_of_continuous_norm_integrable
    {f : X → H} (hf : Continuous f) (μ : ComplexMeasure X) [μ.variation.Regular]
    (hnorm : Integrable (fun x ↦ ‖f x‖) μ.variation) :
    IsPettisIntegrableComplex f μ := by
  refine isPettisIntegrableComplex_of_continuous_seminorm_integrable hf μ fun ν hν ↦ ?_
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (norm_withSeminorms ℂ H) ν hν
  refine (hnorm.const_mul (C : ℝ)).mono' (hν.comp hf).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (apply_nonneg ν _)]
  refine (hC (f x)).trans ?_
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  gcongr
  exact Seminorm.finset_sup_apply_le (norm_nonneg _) fun _ _ ↦ le_rfl

/-- **Remark C.4.3.13 — Operator-norm Banach space `H →L[ℂ] H` specialization of Theorem C.4.3.5**:
a norm-continuous operator family `T : X → (H →L[ℂ] H)` with `x ↦ ‖T x‖` integrable against
`μ.variation` is Pettis `μ`-integrable in `H →L[ℂ] H`. -/
theorem isPettisIntegrableComplex_opNorm_of_continuous_norm_integrable
    {T : X → H →L[ℂ] H} (hT : Continuous T) (μ : ComplexMeasure X) [μ.variation.Regular]
    (hnorm : Integrable (fun x ↦ ‖T x‖) μ.variation) :
    IsPettisIntegrableComplex T μ := by
  refine isPettisIntegrableComplex_of_continuous_seminorm_integrable hT μ fun ν hν ↦ ?_
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (norm_withSeminorms ℂ (H →L[ℂ] H)) ν hν
  refine (hnorm.const_mul (C : ℝ)).mono' (hν.comp hT).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (apply_nonneg ν _)]
  refine (hC (T x)).trans ?_
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  gcongr
  exact Seminorm.finset_sup_apply_le (norm_nonneg _) fun _ _ ↦ le_rfl

/-- **Remark C.4.3.13 — Strong operator topology `B_SOT(H) = H →Lₚₜ[ℂ] H` specialization of
Theorem C.4.3.5**:
since `H →Lₚₜ[ℂ] H` is a quasi-complete Hausdorff locally convex complex TVS, any strongly
continuous operator family `T : X → (H →Lₚₜ[ℂ] H)` whose pointwise orbits `x ↦ ‖T x v‖` are
`μ.variation`-integrable for every `v : H` is Pettis `μ`-integrable in `H →Lₚₜ[ℂ] H` for every
finite complex Radon measure `μ`. -/
theorem isPettisIntegrableComplex_sot_of_continuous_pointwise_integrable
    {T : X → H →Lₚₜ[ℂ] H} (hT : Continuous T) (μ : ComplexMeasure X) [μ.variation.Regular]
    (hpt : ∀ v : H, Integrable (fun x ↦ ‖T x v‖) μ.variation) :
    IsPettisIntegrableComplex T μ := by
  refine isPettisIntegrableComplex_of_continuous_seminorm_integrable hT μ fun ν hν ↦ ?_
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
    (PointwiseConvergenceCLM.withSeminorms (σ := RingHom.id ℂ) (E := H) (F := H)) ν hν
  have hsum_int : Integrable (fun x ↦ (C : ℝ) * ∑ v ∈ s, ‖T x v‖) μ.variation := by
    have hsum : ∀ t : Finset H, Integrable (fun x ↦ ∑ v ∈ t, ‖T x v‖) μ.variation := fun t ↦ by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih =>
          have h : (fun x ↦ ∑ v ∈ Finset.cons a s' ha, ‖T x v‖) =
              (fun x ↦ ‖T x a‖) + (fun x ↦ ∑ v ∈ s', ‖T x v‖) := by
            ext x
            exact Finset.sum_cons ha
          rw [h]
          exact (hpt a).add ih
    exact (hsum s).const_mul (C : ℝ)
  refine hsum_int.mono' (hν.comp hT).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (apply_nonneg ν _)]
  refine (hC (T x)).trans ?_
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  gcongr
  refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v hv ↦ ?_
  exact Finset.single_le_sum (f := fun w ↦ ‖T x w‖) (fun _ _ ↦ norm_nonneg _) hv

/-- **Remark C.4.3.13 — Bounded strongly continuous family in `B_SOT(H)`**:
any strongly continuous, uniformly operator-norm bounded family `T : X → (H →Lₚₜ[ℂ] H)` is Pettis
`μ`-integrable for every finite complex Radon measure `μ`. -/
theorem isPettisIntegrableComplex_sot_of_continuous_bdd
    {T : X → H →Lₚₜ[ℂ] H} (hT : Continuous T) {C : ℝ}
    (hC : ∀ x : X, ‖PointwiseConvergenceCLM.toCLM (T x)‖ ≤ C)
    (μ : ComplexMeasure X) [μ.variation.Regular] :
    IsPettisIntegrableComplex T μ := by
  refine isPettisIntegrableComplex_sot_of_continuous_pointwise_integrable hT μ fun v ↦ ?_
  have hcont_v : Continuous (fun x ↦ T x v) :=
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H v).continuous.comp hT
  exact Integrable.of_bound hcont_v.norm.aestronglyMeasurable (C * ‖v‖)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact ((PointwiseConvergenceCLM.toCLM (T x)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg v)))

end RemarkC_4_3_13

section RemarkC_4_3_13_Operations

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Evaluation at a vector `v : H` commutes with Pettis integration in `B_SOT(H) = H →Lₚₜ[ℂ] H`. -/
theorem apply_pettisIntegralComplex_sot {T : X → H →Lₚₜ[ℂ] H} {μ : ComplexMeasure X}
    (hT : IsPettisIntegrableComplex T μ) (v : H) :
    (pettisIntegralComplex T μ) v = pettisIntegralComplex (fun x ↦ T x v) μ :=
  map_pettisIntegralComplex hT (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H v)

/-- **Lemma C.4.3.9 in `B_SOT(H)`**: for every `v : H`,
`‖(pettisIntegralComplex T μ) v‖ ≤ ∫ x, ‖T x v‖ ∂|μ|`. -/
theorem norm_apply_pettisIntegralComplex_sot_le {T : X → H →Lₚₜ[ℂ] H} {μ : ComplexMeasure X}
    (hT : IsPettisIntegrableComplex T μ) (v : H)
    (hv : Integrable (fun x ↦ ‖T x v‖) μ.variation) :
    ‖(pettisIntegralComplex T μ) v‖ ≤ ∫ x, ‖T x v‖ ∂μ.variation := by
  let ν : Seminorm ℂ (H →Lₚₜ[ℂ] H) :=
    PointwiseConvergenceCLM.seminorm (σ := RingHom.id ℂ) (E := H) (F := H) v
  have hν_cont : Continuous ν :=
    ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H v).continuous).norm
  exact seminorm_pettisIntegralComplex_le hT ν hν_cont hv

/-- **Lemma C.4.3.12 in `B_SOT(H)`**: if a filter/net `T_i : X → (H →Lₚₜ[ℂ] H)` of Pettis
`μ`-integrable operators converges uniformly in the strong operator topology to `T` (i.e., for
every `v : H`, `sup_x ‖T_i x v - T x v‖ → 0`), then
`pettisIntegralComplex (T_i) μ → pettisIntegralComplex T μ` in `H →Lₚₜ[ℂ] H`. -/
theorem tendsto_pettisIntegralComplex_sot_of_tendstoUniformly
    {ι : Type*} {l : Filter ι} {T : ι → X → H →Lₚₜ[ℂ] H} {T₀ : X → H →Lₚₜ[ℂ] H}
    {μ : ComplexMeasure X}
    (hTi : ∀ᶠ i in l, IsPettisIntegrableComplex (T i) μ)
    (hT₀ : IsPettisIntegrableComplex T₀ μ)
    (hunif : ∀ (v : H) (ε : ℝ), 0 < ε → ∀ᶠ i in l, ∀ x : X, ‖T i x v - T₀ x v‖ < ε) :
    Tendsto (fun i ↦ pettisIntegralComplex (T i) μ) l (𝓝 (pettisIntegralComplex T₀ μ)) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro v
  simp_rw [apply_pettisIntegralComplex_sot hT₀ v]
  have hTi_v : ∀ᶠ i in l, IsPettisIntegrableComplex (fun x ↦ T i x v) μ :=
    hTi.mono fun i hi ↦ hi.comp_continuousLinearMap
      (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H v)
  have hT₀_v : IsPettisIntegrableComplex (fun x ↦ T₀ x v) μ :=
    hT₀.comp_continuousLinearMap (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H v)
  have hcongr : (fun i ↦ (pettisIntegralComplex (T i) μ) v) =ᶠ[l]
      (fun i ↦ pettisIntegralComplex (fun x ↦ T i x v) μ) :=
    hTi.mono fun i hi ↦ apply_pettisIntegralComplex_sot hi v
  refine (tendsto_congr' hcongr.symm).mp ?_
  refine tendsto_pettisIntegralComplex_of_tendstoUniformly hTi_v hT₀_v fun ν hν ε hε ↦ ?_
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (norm_withSeminorms ℂ H) ν hν
  let δ : ℝ := ε / ((C : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hunif v δ hδ] with i hi x
  have hle : ν (T i x v - T₀ x v) ≤ (C : ℝ) * ‖T i x v - T₀ x v‖ := by
    refine (hC (T i x v - T₀ x v)).trans ?_
    rw [smul_apply, NNReal.smul_def, smul_eq_mul]
    gcongr
    exact Seminorm.finset_sup_apply_le (norm_nonneg _) fun _ _ ↦ le_rfl
  calc ν (T i x v - T₀ x v)
      ≤ (C : ℝ) * ‖T i x v - T₀ x v‖ := hle
    _ ≤ (C : ℝ) * δ := mul_le_mul_of_nonneg_left (hi x).le C.coe_nonneg
    _ < ((C : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one (C : ℝ)) hδ
    _ = ε := mul_div_cancel₀ ε (by positivity)

end RemarkC_4_3_13_Operations

/-! ### Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on `H = EuclideanSpace ℂ (Fin 2)` and the compact Hausdorff space
`X = Set.Icc (0 : ℝ) 1`: the continuous diagonal scaling family `t ↦ (t : ℂ) • id` in
`B_SOT(H) = H →Lₚₜ[ℂ] H` is Pettis integrable against a regular Dirac complex measure at
`t₀ = 1/2`, with exact Pettis integral `(1/2 : ℂ) • id`. -/
theorem example_sot_pettisIntegral_euclidean :
    let H := EuclideanSpace ℂ (Fin 2)
    let X := Set.Icc (0 : ℝ) 1
    let t₀ : X := ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩
    let μ : VectorMeasure.regularSubmodule X ℂ := VectorMeasure.regularSubmodule.dirac t₀
    let T : X → H →Lₚₜ[ℂ] H := fun t ↦
      ((t.1 : ℂ) • ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        (ContinuousLinearMap.id ℂ H))
    IsPettisIntegrableComplex T (μ : ComplexMeasure X) ∧
      pettisIntegralComplex T (μ : ComplexMeasure X) =
        (((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
          (ContinuousLinearMap.id ℂ H)) := by
  intro H X t₀ μ T
  have hT_cont : Continuous T :=
    (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const
  have hpettis : IsPettisIntegrableComplex T (μ : ComplexMeasure X) :=
    isPettisIntegrableComplex_of_continuous_compact hT_cont (μ : ComplexMeasure X)
  refine ⟨hpettis, ?_⟩
  refine pettisIntegralComplex_eq_of_forall_dual hpettis fun φ ↦ ?_
  have hdirac : (μ : ComplexMeasure X) = VectorMeasure.dirac t₀ 1 :=
    VectorMeasure.regularSubmodule.coe_dirac t₀
  have hmeas : StronglyMeasurable (fun x : X ↦ φ (T x)) :=
    (φ.continuous.comp hT_cont).stronglyMeasurable
  rw [hdirac, VectorMeasure.integral_dirac' (f := fun x : X ↦ φ (T x)) hmeas,
    ContinuousLinearMap.mul_apply', mul_one]

end NonVacuityWitness

end MeasureTheory
