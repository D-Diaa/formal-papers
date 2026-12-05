module

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Locally Essentially Bounded Vector Potentials and Magnetic Fractional Operators

For a topological measure space `(X, μ)` and normed space `F`, and subsequently for a
finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` with Lebesgue
measure `volume`, this module develops:

1. **Locally essentially bounded maps (`PaperLib.MeasureTheory.LocallyEssBounded`)**:
   `f ∈ L^∞_{\mathrm{loc}}(X, μ; F)` means every `x : X` admits `U ∈ 𝓝 x` with
   `MemLp f ⊤ (μ.restrict U)`. We prove global a.e. strong measurability, compact-set and
   closed-ball characterizations, algebraic/a.e./continuity permanence, local integrability, and
   separation witnesses (`id` and a singular radial field).
2. **Midpoint magnetic phase (`PaperLib.MagneticSobolev.magneticPhase`)**:
   `Φ_A(x, y) = exp (i ⟪x - y, A ((x + y) / 2)⟫_ℝ)` satisfies unit modulus, Hermitian symmetry,
   the pointwise diamagnetic inequality, and `‖1 - Φ_A(x, y)‖ ≤ ‖A ((x + y) / 2)‖ * ‖x - y‖`.
   Quasi-measure-preservation of `PaperLib.MagneticSobolev.midpointMap` gives a.e. potential
   invariance, product measurability, and local `O(‖x - y‖)` phase bounds on product balls for
   `A ∈ L^∞_{\mathrm{loc}}`.
3. **Magnetic difference quotients, Gagliardo energy, and
   `PaperLib.MagneticSobolev.MagneticFracSobolev`**:
   `PaperLib.MagneticSobolev.magneticDiffFun`, `PaperLib.MagneticSobolev.magneticGagliardoEnergy`,
   `PaperLib.MagneticSobolev.magneticGagliardoSeminorm`, the real inner product space
   `PaperLib.MagneticSobolev.MagneticFracSobolev Ω s A` (`H^s_A(Ω)`), and non-zero zero-potential
   witnesses.
4. **Pointwise principal-value magnetic fractional Laplacian**:
   convergence of `PaperLib.MagneticSobolev.magneticFracLaplacianEps` as `ε → 0⁺` to
   `PaperLib.MagneticSobolev.magneticFracLaplacian` for `0 < s < 1`, `A ∈ C^1`, and `u ∈ C^2_c`,
   and recovery of `TauCeti.RealFracSobolev.fracLaplacianPointwiseC` at `A = 0`.

## Main declarations

* `PaperLib.MeasureTheory.LocallyEssBounded`, `PaperLib.MeasureTheory.locallyEssBounded_def`,
  `PaperLib.MeasureTheory.locallyEssBounded_iff`,
  `PaperLib.MeasureTheory.LocallyEssBounded.aestronglyMeasurable`,
  `PaperLib.MeasureTheory.locallyEssBounded_iff_isCompact`,
  `PaperLib.MeasureTheory.locallyEssBounded_iff_closedBall`,
  `PaperLib.MeasureTheory.LocallyEssBounded.exists_ae_norm_le_ball`,
  `PaperLib.MeasureTheory.Continuous.locallyEssBounded`,
  `PaperLib.MeasureTheory.MemLp.locallyEssBounded`,
  `PaperLib.MeasureTheory.LocallyEssBounded.locallyIntegrable`,
  `PaperLib.MeasureTheory.locallyEssBounded_id_and_not_memLp_top`,
  `PaperLib.MeasureTheory.exists_not_locallyEssBounded_volume`.
* `PaperLib.MagneticSobolev.magneticPhase`, `PaperLib.MagneticSobolev.magneticPhase_def`,
  `PaperLib.MagneticSobolev.norm_magneticPhase`, `PaperLib.MagneticSobolev.magneticPhase_self`,
  `PaperLib.MagneticSobolev.magneticPhase_zero_pot`,
  `PaperLib.MagneticSobolev.magneticPhase_swap`,
  `PaperLib.MagneticSobolev.magneticPhase_mul_swap`,
  `PaperLib.MagneticSobolev.magneticPhase_ne_zero`,
  `PaperLib.MagneticSobolev.abs_norm_sub_norm_le_norm_sub_magneticPhase`,
  `PaperLib.MagneticSobolev.norm_one_sub_magneticPhase_le`.
* `PaperLib.MagneticSobolev.midpointMap`,
  `PaperLib.MagneticSobolev.quasiMeasurePreserving_midpointMap`,
  `PaperLib.MagneticSobolev.magneticPhase_ae_eq_of_ae_eq`,
  `PaperLib.MagneticSobolev.aestronglyMeasurable_magneticPhase`,
  `PaperLib.MagneticSobolev.ae_norm_one_sub_magneticPhase_le_on_ball_prod`.
* `PaperLib.MagneticSobolev.magneticDiffFun`, `PaperLib.MagneticSobolev.magneticGagliardoEnergy`,
  `PaperLib.MagneticSobolev.magneticGagliardoSeminorm`,
  `PaperLib.MagneticSobolev.MagneticFracSobolev`,
  `PaperLib.MagneticSobolev.MagneticFracSobolev.diffLp`,
  `PaperLib.MagneticSobolev.MagneticFracSobolev.instNormedAddCommGroup`,
  `PaperLib.MagneticSobolev.MagneticFracSobolev.instInnerProductSpace`,
  `PaperLib.MagneticSobolev.MagneticFracSobolev.ofCompactSupportZero`,
  `PaperLib.MagneticSobolev.MagneticFracSobolev.exists_nonzero_mem_magneticFracSobolev_zero`.
* `PaperLib.MagneticSobolev.magneticFracLaplacianEps`,
  `PaperLib.MagneticSobolev.magneticFracLaplacian`,
  `PaperLib.MagneticSobolev.integrable_magneticFracLaplacian_integrand`,
  `PaperLib.MagneticSobolev.tendsto_magneticFracLaplacianEps`,
  `PaperLib.MagneticSobolev.fracLaplacianPointwiseC_eq_const_mul_magneticFracLaplacian_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace PaperLib.MeasureTheory

private theorem ae_norm_le_toReal_eLpNormEssSup {X F : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup F] {f : X → F} {μ : Measure X} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNormEssSup f μ).toReal := by
  have hne : eLpNormEssSup f μ ≠ ⊤ := by
    simpa [eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_ne_top
  filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with x hx
  rw [← toReal_eNorm]; exact ENNReal.toReal_mono hne hx

private theorem memLp_top_of_bound_seminorm {X F : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup F] {f : X → F} {μ : Measure X} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLp f ⊤ μ := by
  refine memLp_top_of_bound_eNorm hf C.toNNReal ?_
  filter_upwards [hfC] with x hx
  rw [← ofReal_norm, ENNReal.ofReal_le_coe]; simpa [Real.coe_toNNReal _ hC] using hx

section LocallyEssBounded

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [SeminormedAddCommGroup F]
  {f g : X → F} {μ : Measure X}

/-- A map `f : X → F` is *locally essentially bounded* with respect to `μ` if every point `x : X`
admits a neighborhood `U ∈ 𝓝 x` on which `f` belongs to `L^∞(μ.restrict U)`. -/
def LocallyEssBounded (f : X → F) (μ : Measure X := by volume_tac) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, MemLp f ⊤ (μ.restrict U)

/-- Definitional equality for `PaperLib.MeasureTheory.LocallyEssBounded`. -/
theorem locallyEssBounded_def (f : X → F) (μ : Measure X) :
    LocallyEssBounded f μ = ∀ x : X, ∃ U ∈ 𝓝 x, MemLp f ⊤ (μ.restrict U) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.LocallyEssBounded`. -/
@[grind =]
theorem locallyEssBounded_iff (f : X → F) (μ : Measure X) :
    LocallyEssBounded f μ ↔ ∀ x : X, ∃ U ∈ 𝓝 x, MemLp f ⊤ (μ.restrict U) := Iff.rfl

/-- Any globally essentially bounded map is locally essentially bounded. -/
theorem MemLp.locallyEssBounded (hf : MemLp f ⊤ μ) : LocallyEssBounded f μ := fun _ ↦
  ⟨univ, univ_mem, hf.restrict univ⟩

/-- The zero map is locally essentially bounded. -/
theorem locallyEssBounded_zero : LocallyEssBounded (0 : X → F) μ :=
  MemLp.locallyEssBounded (MemLp.zero (p := ⊤) (μ := μ))

/-- Every constant map is locally essentially bounded. -/
theorem locallyEssBounded_const (c : F) : LocallyEssBounded (fun _ : X ↦ c) μ :=
  MemLp.locallyEssBounded (memLp_top_const_eNorm (c := c) eNorm_ne_top)

/-- Pointwise sum of two locally essentially bounded maps is locally essentially bounded. -/
theorem LocallyEssBounded.add (hf : LocallyEssBounded f μ) (hg : LocallyEssBounded g μ) :
    LocallyEssBounded (f + g) μ := fun x ↦ by
  obtain ⟨U₁, hU₁, hfU₁⟩ := hf x; obtain ⟨U₂, hU₂, hgU₂⟩ := hg x
  exact ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂,
    (hfU₁.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).add
      (hgU₂.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))⟩

/-- Negation of a locally essentially bounded map is locally essentially bounded. -/
theorem LocallyEssBounded.neg (hf : LocallyEssBounded f μ) : LocallyEssBounded (-f) μ := fun x ↦ by
  obtain ⟨U, hU, hfU⟩ := hf x
  exact ⟨U, hU, hfU.of_le_eNorm hfU.aestronglyMeasurable.neg (.of_forall fun _ ↦ by simp)⟩

/-- Pointwise difference of two locally essentially bounded maps is locally essentially bounded. -/
theorem LocallyEssBounded.sub (hf : LocallyEssBounded f μ) (hg : LocallyEssBounded g μ) :
    LocallyEssBounded (f - g) μ := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves local essential boundedness. -/
theorem LocallyEssBounded.const_smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 F]
    [IsBoundedSMul 𝕜 F] (hf : LocallyEssBounded f μ) (c : 𝕜) :
    LocallyEssBounded (c • f) μ := fun x ↦ by
  obtain ⟨U, hU, hfU⟩ := hf x
  refine ⟨U, hU, memLp_top_of_bound_seminorm
    ((continuous_const.smul continuous_id).comp_aestronglyMeasurable hfU.aestronglyMeasurable)
    (mul_nonneg (norm_nonneg c) (ENNReal.toReal_nonneg (a := eLpNormEssSup f (μ.restrict U)))) ?_⟩
  filter_upwards [ae_norm_le_toReal_eLpNormEssSup hfU] with y hy
  exact (norm_smul_le c (f y)).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg c))

/-- Congruence a.e. preserves local essential boundedness. -/
theorem LocallyEssBounded.congr_ae (hf : LocallyEssBounded f μ) (h : f =ᵐ[μ] g) :
    LocallyEssBounded g μ := fun x ↦
  let ⟨U, hU, hfU⟩ := hf x; ⟨U, hU, hfU.ae_eq (ae_restrict_of_ae h)⟩

/-- With respect to a locally finite measure, every locally essentially bounded function is locally
integrable. -/
theorem LocallyEssBounded.locallyIntegrable [IsLocallyFiniteMeasure μ]
    (hf : LocallyEssBounded f μ) : LocallyIntegrable f μ := fun x ↦ by
  obtain ⟨U, hU, hfU⟩ := hf x; obtain ⟨V, hV, hV_fin⟩ := μ.finiteAt_nhds x
  have : IsFiniteMeasure (μ.restrict (U ∩ V)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using (measure_mono inter_subset_right).trans_lt hV_fin⟩
  refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
  rw [IntegrableOn, ← memLp_one_iff_integrable]
  exact (hfU.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).mono_exponent le_top

/-- Every locally essentially bounded map on a second-countable space is globally a.e. strongly
measurable. -/
theorem LocallyEssBounded.aestronglyMeasurable [SecondCountableTopology X]
    (hf : LocallyEssBounded f μ) : AEStronglyMeasurable f μ := by
  have hopen : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ MemLp f ⊤ (μ.restrict V) := fun x ↦ by
    obtain ⟨U, hU, hfU⟩ := hf x; obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    exact ⟨V, hV_open, hxV, hfU.mono_measure (Measure.restrict_mono hVU le_rfl)⟩
  choose V hV_open hxV hV_mem using hopen
  obtain ⟨T, hT_count, hT_un⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have huniv : (⋃ i : T, V i.1) = univ := by
    simpa only [iUnion_coe_set] using
      hT_un.trans (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hxV x⟩)
  have : Countable T := hT_count.to_subtype
  rw [← Measure.restrict_univ (μ := μ), ← huniv, aestronglyMeasurable_iUnion_iff]
  exact fun i ↦ (hV_mem i.1).aestronglyMeasurable

/-- On a second-countable locally compact space with open measurable sets, `LocallyEssBounded f μ`
is equivalent to `MemLp f ⊤ (μ.restrict K)` for every compact set `K`. -/
theorem locallyEssBounded_iff_isCompact [LocallyCompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] :
    LocallyEssBounded f μ ↔ ∀ K : Set X, IsCompact K → MemLp f ⊤ (μ.restrict K) := by
  constructor
  · intro hf K hK
    have hf_aesm : AEStronglyMeasurable f (μ.restrict K) := hf.aestronglyMeasurable.restrict
    have hopen : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ MemLp f ⊤ (μ.restrict V) := fun x ↦ by
      obtain ⟨U, hU, hfU⟩ := hf x; obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
      exact ⟨V, hV_open, hxV, hfU.mono_measure (Measure.restrict_mono hVU le_rfl)⟩
    choose V hV_open hxV hV_mem using hopen
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV_open fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
    set M : ℝ := ∑ x ∈ s, (eLpNormEssSup f (μ.restrict (V x))).toReal
    have hbound : ∀ x ∈ s, ∀ᵐ y ∂μ, y ∈ V x → ‖f y‖ ≤ M := fun x hx ↦ by
      have hle := ae_norm_le_toReal_eLpNormEssSup (hV_mem x)
      rw [ae_restrict_iff' (hV_open x).measurableSet] at hle
      exact hle.mono fun y hy hyV ↦ (hy hyV).trans (Finset.single_le_sum
        (f := fun z ↦ (eLpNormEssSup f (μ.restrict (V z))).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) hx)
    set W : Set X := ⋃ x ∈ s, V x
    have hW_open : IsOpen W := isOpen_biUnion fun x _ ↦ hV_open x
    have hW_ae : ∀ᵐ y ∂μ.restrict W, ‖f y‖ ≤ M := by
      rw [ae_restrict_iff' hW_open.measurableSet]
      refine ((ae_ball_iff s.finite_toSet.countable).mpr hbound).mono fun y hy hyW ↦ ?_
      obtain ⟨x, hxs, hyV⟩ := mem_iUnion₂.mp hyW; exact hy x hxs hyV
    exact memLp_top_of_bound_seminorm hf_aesm (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      (ae_mono (Measure.restrict_mono hs le_rfl) hW_ae)
  · intro h x; obtain ⟨K, hK, hK_nhds⟩ := exists_compact_mem_nhds x; exact ⟨K, hK_nhds, h K hK⟩

/-- Every continuous map on a second-countable locally compact space with open measurable sets is
locally essentially bounded. -/
theorem Continuous.locallyEssBounded [LocallyCompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] (hf : Continuous f) : LocallyEssBounded f μ := by
  rw [locallyEssBounded_iff_isCompact]; intro K hK
  obtain ⟨C, hC⟩ := (hK.image hf).isBounded.exists_norm_le
  set U : Set X := f ⁻¹' Metric.ball 0 (|C| + 1)
  have hKU : K ⊆ U := fun y hy ↦ by
    rw [mem_preimage, mem_ball, dist_zero_right]
    exact (hC (f y) (mem_image_of_mem f hy)).trans_lt (by linarith [le_abs_self C])
  have hU_ae : ∀ᵐ y ∂μ.restrict U, ‖f y‖ ≤ |C| + 1 := by
    rw [ae_restrict_iff' (isOpen_ball.preimage hf).measurableSet]
    exact .of_forall fun y hy ↦ (mem_ball_zero_iff.mp hy).le
  exact memLp_top_of_bound_seminorm hf.aestronglyMeasurable.restrict (by positivity)
    (ae_mono (Measure.restrict_mono hKU le_rfl) hU_ae)

end LocallyEssBounded

section LocallyEssBoundedFiniteDim

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup F] {f : E → F} {μ : Measure E}

/-- On a finite-dimensional real normed space, `LocallyEssBounded f μ` holds if and only if `f` is
globally a.e. strongly measurable and essentially bounded on every closed ball centered at `0`. -/
theorem locallyEssBounded_iff_closedBall :
    LocallyEssBounded f μ ↔
      AEStronglyMeasurable f μ ∧
        ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧
          ∀ᵐ x ∂μ.restrict (Metric.closedBall 0 R), ‖f x‖ ≤ M := by
  constructor
  · intro hf; refine ⟨hf.aestronglyMeasurable, fun R _ ↦ ?_⟩
    have hK := (locallyEssBounded_iff_isCompact.mp hf) (closedBall 0 R) (isCompact_closedBall 0 R)
    exact ⟨(eLpNormEssSup f (μ.restrict (closedBall 0 R))).toReal, ENNReal.toReal_nonneg,
      ae_norm_le_toReal_eLpNormEssSup hK⟩
  · rintro ⟨hf_aesm, hball⟩; rw [locallyEssBounded_iff_isCompact]; intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E)
    obtain ⟨M, hM_nn, hM⟩ := hball (max R 0) (le_max_right R 0)
    exact memLp_top_of_bound_seminorm hf_aesm.restrict hM_nn
      (ae_mono (Measure.restrict_mono (hKR.trans (closedBall_subset_closedBall (le_max_left R 0)))
        le_rfl) hM)

/-- Any locally essentially bounded map on a finite-dimensional real normed space is essentially
bounded on every open ball `Metric.ball 0 R`. -/
theorem LocallyEssBounded.exists_ae_norm_le_ball (hf : LocallyEssBounded f μ) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ.restrict (Metric.ball 0 R), ‖f x‖ ≤ M := by
  obtain ⟨M, hM_nn, hM⟩ := (locallyEssBounded_iff_closedBall.mp hf).2 (max R 0) (le_max_right R 0)
  exact ⟨M, hM_nn, ae_mono (Measure.restrict_mono
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left R 0))) le_rfl) hM⟩

end LocallyEssBoundedFiniteDim

section LocallyEssBoundedWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_unit_vec : ∃ e₀ : E, ‖e₀‖ = 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); refine ⟨‖v₀‖⁻¹ • v₀, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]

/-- On any nontrivial finite-dimensional real inner product space, the identity map is locally
essentially bounded but not globally in `L^∞`. -/
theorem locallyEssBounded_id_and_not_memLp_top :
    LocallyEssBounded (id : E → E) volume ∧ ¬ MemLp (id : E → E) ⊤ volume := by
  refine ⟨Continuous.locallyEssBounded continuous_id, fun hmem ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := exists_unit_vec (E := E)
  set M : ℝ := (eLpNormEssSup (id : E → E) volume).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hB_sub : ball ((M + 2) • e₀) 1 ⊆ {x : E | ¬ ‖x‖ ≤ M} := fun x hx hle' ↦ by
    have hdist : ‖x - (M + 2) • e₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
    have htri : ‖(M + 2) • e₀‖ - ‖x - (M + 2) • e₀‖ ≤ ‖x‖ := by
      simpa [sub_sub_cancel, norm_sub_rev] using
        norm_sub_norm_le ((M + 2) • e₀) ((M + 2) • e₀ - x)
    have hnorm : ‖(M + 2) • e₀‖ = M + 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one]
    linarith
  exact (measure_ball_pos (volume : Measure E) ((M + 2) • e₀) zero_lt_one).ne'
    (measure_mono_null hB_sub (ae_iff.mp (ae_norm_le_toReal_eLpNormEssSup hmem)))

/-- On any nontrivial finite-dimensional real inner product space, there exists a Borel-measurable
(hence a.e. strongly measurable) vector field that fails to be locally essentially bounded. -/
theorem exists_not_locallyEssBounded_volume :
    ∃ B : E → E, AEStronglyMeasurable B volume ∧ ¬ LocallyEssBounded B volume := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vec (E := E)
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 1
  have hα_pos : 0 < α := by positivity
  set B : E → E := fun x ↦ (‖x‖ ^ (-α)) • e₀
  refine ⟨B, ((measurable_norm.pow_const (-α)).smul_const e₀).aestronglyMeasurable, fun hloc ↦ ?_⟩
  obtain ⟨U, hU_nhds, hU_mem⟩ := hloc 0
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  set M : ℝ := (eLpNormEssSup B (volume.restrict U)).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  set r : ℝ := min (δ / 2) ((M + 2) ^ (-α⁻¹))
  have hr_pos : 0 < r := lt_min (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
  set S : Set E := ball (0 : E) r \ {0}
  have hS_sub : S ⊆ U := sdiff_subset.trans
    ((ball_subset_ball ((min_le_left _ _).trans_lt (by linarith)).le).trans hδ_sub)
  have hS_pos : 0 < volume S := by
    rw [measure_sdiff_null (measure_singleton 0)]; exact measure_ball_pos volume 0 hr_pos
  have hS_big : S ⊆ {x : E | ¬ ‖B x‖ ≤ M} := fun x hx hle' ↦ by
    have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hrpow : M + 2 ≤ ‖x‖ ^ (-α) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hxn_pos
        ((mem_ball_zero_iff.mp hx.1).le.trans (min_le_right _ _)) (neg_nonpos.mpr hα_pos.le)
      rwa [← Real.rpow_mul (by linarith), neg_mul_neg, inv_mul_cancel₀ hα_pos.ne',
        Real.rpow_one] at h1
    rw [show ‖B x‖ = ‖x‖ ^ (-α) by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hxn_pos.le _), he₀, mul_one]] at hle'
    linarith
  exact hS_pos.ne' (nonpos_iff_eq_zero.mp ((calc volume S = volume.restrict U S :=
      (Measure.restrict_eq_self volume hS_sub).symm
    _ ≤ volume.restrict U {x : E | ¬ ‖B x‖ ≤ M} := measure_mono hS_big).trans_eq
    (ae_iff.mp (ae_norm_le_toReal_eLpNormEssSup hU_mem))))

end LocallyEssBoundedWitnesses

end PaperLib.MeasureTheory

namespace PaperLib.MagneticSobolev

private theorem norm_one_sub_cexp_ofReal_mul_I_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [norm_sub_rev, Complex.exp_mul_I, Complex.norm_def,
      Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add, Complex.one_im, sub_zero]
    have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2), Real.sin_sq_add_cos_sq θ]
  have hsin : (2 * |Real.sin (θ / 2)|) ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  have hle1 : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 * |Real.sin (θ / 2)| :=
    le_of_sq_le_sq (by rw [hsq, ← hsin]) (by positivity)
  have hle2 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at hle2; linarith

section MagneticPhase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The midpoint Peierls--Weyl magnetic phase factor
`Φ_A(x, y) = exp (i ⟪x - y, A ((x + y) / 2)⟫_ℝ)` associated with a vector potential `A : E → E`. -/
def magneticPhase (A : E → E) (x y : E) : ℂ :=
  Complex.exp (((⟪x - y, A ((1 / 2 : ℝ) • (x + y))⟫_ℝ : ℝ) : ℂ) * Complex.I)

/-- Definitional formula for `PaperLib.MagneticSobolev.magneticPhase`. -/
theorem magneticPhase_def (A : E → E) (x y : E) :
    magneticPhase A x y =
      Complex.exp (((⟪x - y, A ((1 / 2 : ℝ) • (x + y))⟫_ℝ : ℝ) : ℂ) * Complex.I) := by rfl

@[simp] theorem norm_magneticPhase (A : E → E) (x y : E) : ‖magneticPhase A x y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem magneticPhase_self (A : E → E) (x : E) : magneticPhase A x x = 1 := by
  simp [magneticPhase_def]

@[simp] theorem magneticPhase_zero_pot (x y : E) : magneticPhase (0 : E → E) x y = 1 := by
  simp [magneticPhase_def]

/-- Hermitian antisymmetry of the midpoint phase factor: `Φ_A(y, x) = conj (Φ_A(x, y))`. -/
theorem magneticPhase_swap (A : E → E) (x y : E) :
    magneticPhase A y x = starRingEnd ℂ (magneticPhase A x y) := by
  rw [magneticPhase_def, magneticPhase_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, ← neg_mul, ← Complex.ofReal_neg, add_comm y x, ← neg_sub x y,
    inner_neg_left]

/-- Multiplicative cancellation under swapping arguments: `Φ_A(x, y) * Φ_A(y, x) = 1`. -/
theorem magneticPhase_mul_swap (A : E → E) (x y : E) :
    magneticPhase A x y * magneticPhase A y x = 1 := by
  rw [magneticPhase_swap A y x, mul_comm, Complex.mul_conj', norm_magneticPhase]; simp

/-- Non-vanishing of the magnetic phase factor. -/
theorem magneticPhase_ne_zero (A : E → E) (x y : E) : magneticPhase A x y ≠ 0 :=
  Complex.exp_ne_zero _

/-- Pointwise fractional diamagnetic inequality: `|‖z‖ - ‖w‖| ≤ ‖z - Φ_A(x, y) * w‖`. -/
theorem abs_norm_sub_norm_le_norm_sub_magneticPhase (A : E → E) (x y : E) (z w : ℂ) :
    |‖z‖ - ‖w‖| ≤ ‖z - magneticPhase A x y * w‖ := by
  calc |‖z‖ - ‖w‖| = |‖z‖ - ‖magneticPhase A x y * w‖| := by
        rw [norm_mul, norm_magneticPhase, one_mul]
    _ ≤ ‖z - magneticPhase A x y * w‖ := abs_norm_sub_norm_le z (magneticPhase A x y * w)

/-- Phase oscillation bound: `‖1 - Φ_A(x, y)‖ ≤ ‖A ((x + y) / 2)‖ * ‖x - y‖`. -/
theorem norm_one_sub_magneticPhase_le (A : E → E) (x y : E) :
    ‖(1 : ℂ) - magneticPhase A x y‖ ≤ ‖A ((1 / 2 : ℝ) • (x + y))‖ * ‖x - y‖ := by
  refine (norm_one_sub_cexp_ofReal_mul_I_le ⟪x - y, A ((1 / 2 : ℝ) • (x + y))⟫_ℝ).trans ?_
  rw [mul_comm]; exact abs_real_inner_le_norm (x - y) (A ((1 / 2 : ℝ) • (x + y)))

end MagneticPhase

section MidpointMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Midpoint map `(x, y) ↦ (1 / 2) • (x + y)` on `E × E`. -/
def midpointMap : E × E → E := fun p ↦ (1 / 2 : ℝ) • (p.1 + p.2)

/-- Definitional equality for `PaperLib.MagneticSobolev.midpointMap`. -/
theorem midpointMap_def : (midpointMap : E × E → E) = fun p ↦ (1 / 2 : ℝ) • (p.1 + p.2) := by rfl

@[simp] theorem midpointMap_apply (p : E × E) :
    midpointMap p = (1 / 2 : ℝ) • (p.1 + p.2) := by rfl

end MidpointMap

private def shearMidpointEquiv (E : Type*) [AddCommGroup E] [Module ℝ E] :
    (E × E) ≃ₗ[ℝ] (E × E) where
  toFun p := ((1 / 2 : ℝ) • (p.1 + p.2), p.1 - p.2)
  invFun q := (q.1 + (1 / 2 : ℝ) • q.2, q.1 - (1 / 2 : ℝ) • q.2)
  left_inv p := by ext <;> simp <;> module
  right_inv q := by ext <;> simp <;> module
  map_add' p₁ p₂ := by ext <;> simp <;> module
  map_smul' c p := by ext <;> simp <;> module

section MidpointMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The midpoint map `(x, y) ↦ (x + y) / 2` is quasi-measure-preserving with respect to product
Lebesgue measure `volume.prod volume` and `volume`. -/
theorem quasiMeasurePreserving_midpointMap :
    QuasiMeasurePreserving (midpointMap (E := E)) (volume.prod volume) volume := by
  let T := shearMidpointEquiv E
  have hprod_haar :
      Measure.IsAddHaarMeasure ((volume : Measure E).prod (volume : Measure E)) := by
    let b := (stdOrthonormalBasis ℝ E).toBasis
    have hb : (b.prod b).addHaar = (volume : Measure E).prod volume := by
      rw [b.prod_addHaar b, OrthonormalBasis.addHaar_eq_volume]
    exact hb ▸ isAddHaarMeasure_basis_addHaar (b.prod b)
  have hmap_haar : Measure.IsAddHaarMeasure (((volume : Measure E).prod volume).map T) :=
    Measure.MapLinearEquiv.isAddHaarMeasure _ T
  have hqmp_T : QuasiMeasurePreserving T (volume.prod volume) (volume.prod volume) :=
    ⟨T.toContinuousLinearEquiv.continuous.measurable.aemeasurable,
      Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  rw [show (midpointMap (E := E)) = Prod.fst ∘ T from by ext p; rfl]
  exact Measure.quasiMeasurePreserving_fst.comp hqmp_T

/-- Changing a vector potential `A` on a Lebesgue-null set preserves `Φ_A` almost everywhere on
`E × E`. -/
theorem magneticPhase_ae_eq_of_ae_eq {A₁ A₂ : E → E} (hA : A₁ =ᵐ[volume] A₂) :
    (fun p : E × E ↦ magneticPhase A₁ p.1 p.2) =ᵐ[volume.prod volume]
      (fun p : E × E ↦ magneticPhase A₂ p.1 p.2) := by
  filter_upwards [quasiMeasurePreserving_midpointMap.ae_eq_comp hA] with p hp
  simp only [Function.comp_apply, midpointMap_apply] at hp; simp only [magneticPhase_def, hp]

/-- Product a.e. strong measurability of `(x, y) ↦ Φ_A(x, y)` whenever `A` is a.e. strongly
measurable. -/
theorem aestronglyMeasurable_magneticPhase {A : E → E} (hA : AEStronglyMeasurable A volume) :
    AEStronglyMeasurable (fun p : E × E ↦ magneticPhase A p.1 p.2) (volume.prod volume) := by
  have hmid := hA.comp_quasiMeasurePreserving quasiMeasurePreserving_midpointMap
  have hcont : Continuous (fun q : (E × E) × E ↦
      Complex.exp (((⟪q.1.1 - q.1.2, q.2⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by fun_prop
  exact hcont.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hmid)

/-- Uniform `O(‖x - y‖)` phase oscillation bound on product balls for locally essentially bounded
potentials `A`. -/
theorem ae_norm_one_sub_magneticPhase_le_on_ball_prod {A : E → E}
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ p ∂(volume.prod volume).restrict (Metric.ball (0 : E) R ×ˢ Metric.ball (0 : E) R),
        ‖(1 : ℂ) - magneticPhase A p.1 p.2‖ ≤ M * ‖p.1 - p.2‖ := by
  obtain ⟨M, hM_nn, hM⟩ := hA.exists_ae_norm_le_ball R
  rw [ae_restrict_iff' isOpen_ball.measurableSet] at hM
  refine ⟨M, hM_nn, ?_⟩
  rw [ae_restrict_iff' (isOpen_ball.prod isOpen_ball).measurableSet]
  refine (quasiMeasurePreserving_midpointMap.ae hM).mono fun p hp ⟨hp1, hp2⟩ ↦ ?_
  have hmid_mem : midpointMap p ∈ ball (0 : E) R := by
    rw [mem_ball_zero_iff, midpointMap_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_ball_zero_iff.mp hp1, mem_ball_zero_iff.mp hp2, norm_add_le p.1 p.2]
  exact (norm_one_sub_magneticPhase_le A p.1 p.2).trans
    (mul_le_mul_of_nonneg_right (hp hmid_mem) (norm_nonneg _))

end MidpointMeasure

section MagneticGagliardo

section DiffFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Magnetic fractional difference quotient
`D_{s, A} u(x, y) = (u x - Φ_A(x, y) u y) / ‖x - y‖^{dim E / 2 + s}`. -/
def magneticDiffFun (s : ℝ) (A : E → E) (u : E → ℂ) (p : E × E) : ℂ :=
  (u p.1 - magneticPhase A p.1 p.2 * u p.2) /
    ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) / 2 + s) : ℝ) : ℂ)

/-- Definitional formula for `PaperLib.MagneticSobolev.magneticDiffFun`. -/
theorem magneticDiffFun_def (s : ℝ) (A : E → E) (u : E → ℂ) (p : E × E) :
    magneticDiffFun s A u p =
      (u p.1 - magneticPhase A p.1 p.2 * u p.2) /
        ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) / 2 + s) : ℝ) : ℂ) := by rfl

@[simp] theorem magneticDiffFun_diag (s : ℝ) (A : E → E) (u : E → ℂ) (x : E) :
    magneticDiffFun s A u (x, x) = 0 := by simp [magneticDiffFun_def]

/-- Squared norm of `PaperLib.MagneticSobolev.magneticDiffFun` away from the diagonal
`p.1 = p.2`. -/
theorem norm_magneticDiffFun_sq (s : ℝ) (A : E → E) (u : E → ℂ) {p : E × E} (hp : p.1 ≠ p.2) :
    ‖magneticDiffFun s A u p‖ ^ 2 =
      ‖u p.1 - magneticPhase A p.1 p.2 * u p.2‖ ^ 2 /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  rw [magneticDiffFun_def, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), div_pow,
    ← Real.rpow_natCast (‖p.1 - p.2‖ ^ _) 2, ← Real.rpow_mul hpos.le]
  congr 2; ring

end DiffFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product a.e. strong measurability of `PaperLib.MagneticSobolev.magneticDiffFun` when `A` and
`u` are a.e. strongly measurable. -/
theorem aestronglyMeasurable_magneticDiffFun (s : ℝ) {A : E → E} {u : E → ℂ}
    (hA : AEStronglyMeasurable A volume) (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (magneticDiffFun s A u) (volume.prod volume) := by
  have hu1 := hu.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
  have hu2 := hu.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
  have hden : Measurable (fun p : E × E ↦
      (((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) / 2 + s) : ℝ) : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp
      (((continuous_fst.sub continuous_snd).measurable.norm).pow_const _)).inv
  exact ((hu1.sub ((aestronglyMeasurable_magneticPhase hA).mul hu2)).mul
    hden.aestronglyMeasurable).congr (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)

/-- Magnetic Gagliardo energy
`∫⁻ x in Ω, ∫⁻ y in Ω, ‖u x - Φ_A(x, y) u y‖ₑ² / ‖x - y‖ₑ^{n + 2s}` taking values in `[0, ∞]`. -/
def magneticGagliardoEnergy (s : ℝ) (Ω : Set E) (A : E → E) (u : E → ℂ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ∫⁻ y in Ω,
    ‖u x - magneticPhase A x y * u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
      ∂volume ∂volume

/-- Definitional formula for `PaperLib.MagneticSobolev.magneticGagliardoEnergy`. -/
theorem magneticGagliardoEnergy_def (s : ℝ) (Ω : Set E) (A : E → E) (u : E → ℂ) :
    magneticGagliardoEnergy s Ω A u =
      ∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖u x - magneticPhase A x y * u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
          ∂volume ∂volume := by rfl

/-- Real-valued magnetic Gagliardo seminorm `[u]_{H^s_A(Ω)} = (E_{s, A}(Ω; u))^{1/2}`. -/
def magneticGagliardoSeminorm (s : ℝ) (Ω : Set E) (A : E → E) (u : E → ℂ) : ℝ :=
  (magneticGagliardoEnergy s Ω A u).toReal ^ (1 / 2 : ℝ)

/-- Definitional formula for `PaperLib.MagneticSobolev.magneticGagliardoSeminorm`. -/
theorem magneticGagliardoSeminorm_def (s : ℝ) (Ω : Set E) (A : E → E) (u : E → ℂ) :
    magneticGagliardoSeminorm s Ω A u =
      (magneticGagliardoEnergy s Ω A u).toReal ^ (1 / 2 : ℝ) := by rfl

end MagneticGagliardo

section MagneticFracSobolevSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The magnetic fractional Sobolev space `H^s_A(Ω)` consisting of `u ∈ L²(Ω; ℂ)` whose magnetic
difference quotient `PaperLib.MagneticSobolev.magneticDiffFun s A (Ω.indicator u)` belongs to
`L²(Ω × Ω; ℂ)`. -/
@[ext]
structure MagneticFracSobolev (Ω : Set E) (s : ℝ) (A : E → E) where
  /-- The underlying `L²` function on `Ω`. -/
  toLp : Lp ℂ 2 ((volume : Measure E).restrict Ω)
  /-- Square-integrability of the magnetic fractional difference quotient on `Ω × Ω`. -/
  memLp_diff : MemLp (magneticDiffFun s A (Ω.indicator toLp)) 2
    ((volume.prod volume).restrict (Ω ×ˢ Ω))

namespace MagneticFracSobolev

variable {Ω : Set E} {s : ℝ} {A : E → E}

/-- Coercion to a representative function `E → ℂ` via the underlying `L²` element. -/
instance : CoeFun (MagneticFracSobolev Ω s A) (fun _ ↦ E → ℂ) where coe u := u.toLp

@[simp] theorem coe_apply (u : MagneticFracSobolev Ω s A) (x : E) : u x = u.toLp x := rfl

/-- Injectivity of `MagneticFracSobolev.toLp`. -/
theorem toLp_injective : Function.Injective (toLp (Ω := Ω) (s := s) (A := A)) := fun _ _ h ↦
  MagneticFracSobolev.ext h

/-- The magnetic difference quotient of `u : MagneticFracSobolev Ω s A` as an element of
`L²(Ω × Ω; ℂ)`. -/
def diffLp (u : MagneticFracSobolev Ω s A) :
    Lp ℂ 2 ((volume.prod volume).restrict (Ω ×ˢ Ω)) := u.memLp_diff.toLp _

/-- Definitional formula for `MagneticFracSobolev.diffLp`. -/
theorem diffLp_def (u : MagneticFracSobolev Ω s A) : u.diffLp = u.memLp_diff.toLp _ := by rfl

/-- Almost-everywhere representative of `MagneticFracSobolev.diffLp` on `Ω × Ω`. -/
theorem coeFn_diffLp (u : MagneticFracSobolev Ω s A) :
    u.diffLp =ᵐ[(volume.prod volume).restrict (Ω ×ˢ Ω)]
      magneticDiffFun s A (Ω.indicator u.toLp) := u.memLp_diff.coeFn_toLp

private theorem indicator_ae_eq_of_restrict {f g : E → ℂ}
    (h : f =ᵐ[(volume : Measure E).restrict Ω] g) :
    Ω.indicator f =ᵐ[volume] Ω.indicator g := by
  rw [EventuallyEq, ae_iff] at h ⊢
  have hsub : {x : E | Ω.indicator f x ≠ Ω.indicator g x} ⊆ {x : E | f x ≠ g x} ∩ Ω := by
    intro x hx; change Ω.indicator f x ≠ Ω.indicator g x at hx
    by_cases hxΩ : x ∈ Ω <;> simp_all
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans
    ((Measure.le_restrict_apply (μ := volume) Ω _).trans_eq h))

private theorem magneticDiffFun_indicator_ae_eq {f g : E → ℂ}
    (h : f =ᵐ[(volume : Measure E).restrict Ω] g) :
    magneticDiffFun s A (Ω.indicator f) =ᵐ[(volume.prod volume).restrict (Ω ×ˢ Ω)]
      magneticDiffFun s A (Ω.indicator g) := by
  have hind := indicator_ae_eq_of_restrict h
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
    (ν := (volume : Measure E))).ae_eq_comp hind
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
    (ν := (volume : Measure E))).ae_eq_comp hind
  refine ae_restrict_le ?_
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [Function.comp_apply] at hp1 hp2; simp only [magneticDiffFun_def, hp1, hp2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem magneticDiffFun_add (f g : E → ℂ) (p : E × E) :
    magneticDiffFun s A (f + g) p = magneticDiffFun s A f p + magneticDiffFun s A g p := by
  simp only [magneticDiffFun_def, Pi.add_apply, mul_add]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem magneticDiffFun_neg (f : E → ℂ) (p : E × E) :
    magneticDiffFun s A (-f) p = -magneticDiffFun s A f p := by
  simp only [magneticDiffFun_def, Pi.neg_apply, mul_neg]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem magneticDiffFun_sub (f g : E → ℂ) (p : E × E) :
    magneticDiffFun s A (f - g) p = magneticDiffFun s A f p - magneticDiffFun s A g p := by
  simp only [magneticDiffFun_def, Pi.sub_apply, mul_sub]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem magneticDiffFun_smul (c : ℝ) (f : E → ℂ) (p : E × E) :
    magneticDiffFun s A (c • f) p = (c : ℂ) • magneticDiffFun s A f p := by
  simp only [magneticDiffFun_def, Pi.smul_apply, Complex.real_smul, smul_eq_mul]; ring

private theorem memLp_diff_const_smul (c : ℝ) (u : MagneticFracSobolev Ω s A) :
    MemLp (magneticDiffFun s A (Ω.indicator ⇑(c • u.toLp))) 2
      ((volume.prod volume).restrict (Ω ×ˢ Ω)) := by
  refine (u.memLp_diff.const_smul (c : ℂ)).ae_eq ?_
  filter_upwards [magneticDiffFun_indicator_ae_eq (Lp.coeFn_smul c u.toLp)] with p hp
  rw [Pi.smul_apply, ← magneticDiffFun_smul]
  have hind : Ω.indicator (c • ⇑u.toLp) = c • Ω.indicator ⇑u.toLp := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  exact (congrFun (congrArg (magneticDiffFun s A) hind) p ▸ hp).symm

/-- Zero element of `MagneticFracSobolev Ω s A`. -/
instance : Zero (MagneticFracSobolev Ω s A) where
  zero := ⟨0, by
    have hz : magneticDiffFun s A (Ω.indicator (0 : E → ℂ)) = 0 := by
      ext p; simp [magneticDiffFun_def]
    exact (hz ▸ MemLp.zero).ae_eq (magneticDiffFun_indicator_ae_eq
      (Lp.coeFn_zero ℂ 2 ((volume : Measure E).restrict Ω))).symm⟩

/-- Addition on `MagneticFracSobolev Ω s A`. -/
instance : Add (MagneticFracSobolev Ω s A) where
  add u v := ⟨u.toLp + v.toLp, by
    refine (u.memLp_diff.add v.memLp_diff).ae_eq ?_
    filter_upwards [magneticDiffFun_indicator_ae_eq (Lp.coeFn_add u.toLp v.toLp)] with p hp
    rw [Pi.add_apply, ← magneticDiffFun_add]
    have hind : Ω.indicator (⇑u.toLp + ⇑v.toLp) = Ω.indicator ⇑u.toLp + Ω.indicator ⇑v.toLp := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    exact (congrFun (congrArg (magneticDiffFun s A) hind) p ▸ hp).symm⟩

/-- Negation on `MagneticFracSobolev Ω s A`. -/
instance : Neg (MagneticFracSobolev Ω s A) where
  neg u := ⟨-u.toLp, by
    refine u.memLp_diff.neg.ae_eq ?_
    filter_upwards [magneticDiffFun_indicator_ae_eq (Lp.coeFn_neg u.toLp)] with p hp
    rw [Pi.neg_apply, ← magneticDiffFun_neg]
    have hind : Ω.indicator (-⇑u.toLp) = -Ω.indicator ⇑u.toLp := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    exact (congrFun (congrArg (magneticDiffFun s A) hind) p ▸ hp).symm⟩

/-- Subtraction on `MagneticFracSobolev Ω s A`. -/
instance : Sub (MagneticFracSobolev Ω s A) where
  sub u v := ⟨u.toLp - v.toLp, by
    refine (u.memLp_diff.sub v.memLp_diff).ae_eq ?_
    filter_upwards [magneticDiffFun_indicator_ae_eq (Lp.coeFn_sub u.toLp v.toLp)] with p hp
    rw [Pi.sub_apply, ← magneticDiffFun_sub]
    have hind : Ω.indicator (⇑u.toLp - ⇑v.toLp) = Ω.indicator ⇑u.toLp - Ω.indicator ⇑v.toLp := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    exact (congrFun (congrArg (magneticDiffFun s A) hind) p ▸ hp).symm⟩

/-- Real scalar multiplication on `MagneticFracSobolev Ω s A`. -/
instance : SMul ℝ (MagneticFracSobolev Ω s A) where
  smul c u := ⟨c • u.toLp, by exact memLp_diff_const_smul c u⟩

/-- Natural scalar multiplication on `MagneticFracSobolev Ω s A`. -/
instance : SMul ℕ (MagneticFracSobolev Ω s A) where
  smul n u := ⟨n • u.toLp, by
    rw [show n • u.toLp = (n : ℝ) • u.toLp from (Nat.cast_smul_eq_nsmul ℝ n u.toLp).symm]
    exact memLp_diff_const_smul n u⟩

/-- Integer scalar multiplication on `MagneticFracSobolev Ω s A`. -/
instance : SMul ℤ (MagneticFracSobolev Ω s A) where
  smul n u := ⟨n • u.toLp, by
    rw [show n • u.toLp = (n : ℝ) • u.toLp from (Int.cast_smul_eq_zsmul ℝ n u.toLp).symm]
    exact memLp_diff_const_smul n u⟩

@[simp] theorem toLp_zero : (0 : MagneticFracSobolev Ω s A).toLp = 0 := rfl

@[simp] theorem toLp_add (u v : MagneticFracSobolev Ω s A) : (u + v).toLp = u.toLp + v.toLp := rfl

@[simp] theorem toLp_neg (u : MagneticFracSobolev Ω s A) : (-u).toLp = -u.toLp := rfl

@[simp] theorem toLp_sub (u v : MagneticFracSobolev Ω s A) : (u - v).toLp = u.toLp - v.toLp := rfl

@[simp] theorem toLp_smul (c : ℝ) (u : MagneticFracSobolev Ω s A) :
    (c • u).toLp = c • u.toLp := rfl

@[simp] theorem diffLp_zero : (0 : MagneticFracSobolev Ω s A).diffLp = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_diffLp (0 : MagneticFracSobolev Ω s A),
    magneticDiffFun_indicator_ae_eq (Lp.coeFn_zero ℂ 2 ((volume : Measure E).restrict Ω)),
    Lp.coeFn_zero ℂ 2 ((volume.prod volume).restrict (Ω ×ˢ Ω))] with p h1 h2 h3
  rw [h1, toLp_zero, h2, h3, Pi.zero_apply]; simp [magneticDiffFun_def]

@[simp] theorem diffLp_add (u v : MagneticFracSobolev Ω s A) :
    (u + v).diffLp = u.diffLp + v.diffLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_diffLp (u + v), coeFn_diffLp u, coeFn_diffLp v,
    magneticDiffFun_indicator_ae_eq (Lp.coeFn_add u.toLp v.toLp),
    Lp.coeFn_add u.diffLp v.diffLp] with p h1 h2 h3 h4 h5
  rw [h1, toLp_add, h4, h5, Pi.add_apply, h2, h3]
  by_cases hp1 : p.1 ∈ Ω <;> by_cases hp2 : p.2 ∈ Ω <;>
    simp [magneticDiffFun_def, hp1, hp2] <;> ring

@[simp] theorem diffLp_neg (u : MagneticFracSobolev Ω s A) : (-u).diffLp = -u.diffLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_diffLp (-u), coeFn_diffLp u,
    magneticDiffFun_indicator_ae_eq (Lp.coeFn_neg u.toLp), Lp.coeFn_neg u.diffLp] with p h1 h2 h3 h4
  rw [h1, toLp_neg, h3, h4, Pi.neg_apply, h2]
  by_cases hp1 : p.1 ∈ Ω <;> by_cases hp2 : p.2 ∈ Ω <;>
    simp [magneticDiffFun_def, hp1, hp2] <;> ring

@[simp] theorem diffLp_sub (u v : MagneticFracSobolev Ω s A) :
    (u - v).diffLp = u.diffLp - v.diffLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_diffLp (u - v), coeFn_diffLp u, coeFn_diffLp v,
    magneticDiffFun_indicator_ae_eq (Lp.coeFn_sub u.toLp v.toLp),
    Lp.coeFn_sub u.diffLp v.diffLp] with p h1 h2 h3 h4 h5
  rw [h1, toLp_sub, h4, h5, Pi.sub_apply, h2, h3]
  by_cases hp1 : p.1 ∈ Ω <;> by_cases hp2 : p.2 ∈ Ω <;>
    simp [magneticDiffFun_def, hp1, hp2] <;> ring

@[simp] theorem diffLp_smul (c : ℝ) (u : MagneticFracSobolev Ω s A) :
    (c • u).diffLp = c • u.diffLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_diffLp (c • u), coeFn_diffLp u,
    magneticDiffFun_indicator_ae_eq (Lp.coeFn_smul c u.toLp),
    Lp.coeFn_smul c u.diffLp] with p h1 h2 h3 h4
  rw [h1, toLp_smul, h3, h4, Pi.smul_apply, h2]
  by_cases hp1 : p.1 ∈ Ω <;> by_cases hp2 : p.2 ∈ Ω <;>
    simp [magneticDiffFun_def, Complex.real_smul, hp1, hp2] <;> ring

/-- Additive commutative group structure on `MagneticFracSobolev Ω s A`. -/
instance instAddCommGroup : AddCommGroup (MagneticFracSobolev Ω s A) :=
  fast_instance% toLp_injective.addCommGroup _ toLp_zero toLp_add toLp_neg toLp_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `MagneticFracSobolev Ω s A`. -/
instance instModuleReal : Module ℝ (MagneticFracSobolev Ω s A) :=
  fast_instance% toLp_injective.module ℝ
    { toFun := toLp, map_zero' := toLp_zero, map_add' := toLp_add } toLp_smul

/-- The real Hilbert inner product core
`⟪u, v⟫_ℝ = Re ⟪u.toLp, v.toLp⟫_ℂ + Re ⟪u.diffLp, v.diffLp⟫_ℂ` on `MagneticFracSobolev Ω s A`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (MagneticFracSobolev Ω s A) where
  inner u v := RCLike.re ⟪u.toLp, v.toLp⟫_ℂ + RCLike.re ⟪u.diffLp, v.diffLp⟫_ℂ
  conj_inner_symm u v := by
    simp only [conj_trivial, ← inner_conj_symm u.toLp v.toLp,
      ← inner_conj_symm u.diffLp v.diffLp, RCLike.conj_re]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]; rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner]; positivity
  definite u hu := by
    have hsq : ‖u.toLp‖ ^ 2 + ‖u.diffLp‖ ^ 2 = 0 := by simpa only [← norm_sq_eq_re_inner] using hu
    have h0 : ‖u.toLp‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u.toLp‖, sq_nonneg ‖u.diffLp‖]
    exact toLp_injective ((norm_eq_zero.mp (sq_eq_zero_iff.mp h0)).trans toLp_zero.symm)
  add_left u v w := by simp only [toLp_add, diffLp_add, inner_add_left, map_add]; ring
  smul_left u v r := by
    simp only [toLp_smul, diffLp_smul]
    have hs1 : r • u.toLp = (r : ℂ) • u.toLp := by
      simpa only [Complex.coe_algebraMap] using (algebraMap_smul ℂ r u.toLp).symm
    have hs2 : r • u.diffLp = (r : ℂ) • u.diffLp := by
      simpa only [Complex.coe_algebraMap] using (algebraMap_smul ℂ r u.diffLp).symm
    rw [hs1, hs2, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, RCLike.re_to_complex, Complex.conj_ofReal, Complex.re_ofReal_mul]
    ring

/-- Normed additive commutative group structure on `MagneticFracSobolev Ω s A`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MagneticFracSobolev Ω s A) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `MagneticFracSobolev Ω s A`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (MagneticFracSobolev Ω s A) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit formula for the real inner product on `MagneticFracSobolev Ω s A`. -/
theorem inner_def (u v : MagneticFracSobolev Ω s A) :
    ⟪u, v⟫_ℝ = RCLike.re ⟪u.toLp, v.toLp⟫_ℂ + RCLike.re ⟪u.diffLp, v.diffLp⟫_ℂ := rfl

/-- Squared norm identity: `‖u‖² = ‖u.toLp‖² + ‖u.diffLp‖²`. -/
theorem norm_sq_eq (u : MagneticFracSobolev Ω s A) :
    ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖u.diffLp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, ← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner]

/-- `‖u.diffLp‖²` equals the real part of the magnetic Gagliardo energy
`magneticGagliardoEnergy s Ω A (Ω.indicator u.toLp)`. -/
theorem norm_diffLp_sq_eq_magneticGagliardoEnergy (u : MagneticFracSobolev Ω s A) :
    ‖u.diffLp‖ ^ 2 = (magneticGagliardoEnergy s Ω A (Ω.indicator u.toLp)).toReal := by
  have he : eLpNorm (magneticDiffFun s A (Ω.indicator u.toLp)) 2
      ((volume.prod volume).restrict (Ω ×ˢ Ω)) ^ (2 : ℝ) =
      magneticGagliardoEnergy s Ω A (Ω.indicator u.toLp) := by
    have he' := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero
      u.memLp_diff.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at he'
    have hpt : ∀ p : E × E,
        ‖magneticDiffFun s A (Ω.indicator u.toLp) p‖ₑ ^ (2 : ℝ) =
          ‖(Ω.indicator u.toLp) p.1 -
            magneticPhase A p.1 p.2 * (Ω.indicator u.toLp) p.2‖ₑ ^ 2 /
            ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
      rintro ⟨x, y⟩; dsimp only
      by_cases hxy : x = y
      · subst hxy
        rw [magneticDiffFun_diag, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two,
          magneticPhase_self, one_mul, sub_self, eNorm_zero, zero_pow two_ne_zero, ENNReal.zero_div]
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hden_pos : 0 < ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
          Real.rpow_pos_of_pos hpos _
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          norm_magneticDiffFun_sq s A (Ω.indicator u.toLp) (p := (x, y)) hxy]
        dsimp only
        rw [← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hpos,
          ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr hden_pos) ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_mul hden_pos.le, mul_div_cancel₀ _ hden_pos.ne',
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hae : AEMeasurable (fun p : E × E ↦
        ‖(Ω.indicator u.toLp) p.1 - magneticPhase A p.1 p.2 * (Ω.indicator u.toLp) p.2‖ₑ ^ 2 /
          ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
        ((volume.restrict Ω).prod (volume.restrict Ω)) := by
      rw [Measure.prod_restrict]; simp_rw [← hpt]
      exact u.memLp_diff.aestronglyMeasurable.eNorm.pow_const 2
    rw [he', ← Measure.prod_restrict]; simp_rw [hpt]; rw [lintegral_prod _ hae]; rfl
  rw [diffLp_def, Lp.norm_toLp, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat, he]

private theorem memLp_magneticDiffFun_zero_of_compactSupport (hs₀ : 0 < s) (hs₁ : s < 1)
    {φ : E → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω)
    (hφ_lp : MemLp φ 2 ((volume : Measure E).restrict Ω)) :
    MemLp (magneticDiffFun s (0 : E → E) (Ω.indicator ⇑(hφ_lp.toLp φ))) 2
      ((volume.prod volume).restrict (Ω ×ˢ Ω)) := by
  have hind_ae : Ω.indicator ⇑(hφ_lp.toLp φ) =ᵐ[volume] φ := by
    refine (indicator_ae_eq_of_restrict hφ_lp.coeFn_toLp).trans (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp hm))]
  have hmeas := aestronglyMeasurable_magneticDiffFun s aestronglyMeasurable_zero
    hφ.continuous.aestronglyMeasurable
  have hdiff_eq : magneticDiffFun s 0 φ =ᵐ[(volume.prod volume).restrict (Ω ×ˢ Ω)]
      magneticDiffFun s 0 (Ω.indicator ⇑(hφ_lp.toLp φ)) := by
    refine ae_restrict_le ?_
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
      (ν := (volume : Measure E))).ae_eq_comp hind_ae.symm
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
      (ν := (volume : Measure E))).ae_eq_comp hind_ae.symm
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [Function.comp_apply] at hp1 hp2; simp only [magneticDiffFun_def, hp1, hp2]
  suffices hglob : MemLp (magneticDiffFun s (0 : E → E) φ) 2 (volume.prod volume) from
    (hglob.restrict (Ω ×ˢ Ω)).ae_eq hdiff_eq
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have h0 : magneticDiffFun s (0 : E → E) φ = 0 := by
      ext p; rw [show p = (p.1, p.1) from Subsingleton.elim p (p.1, p.1), magneticDiffFun_diag]; rfl
    exact h0 ▸ MemLp.zero
  · rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hre := memFractionalDirichletDomain_of_contDiff_of_hasCompactSupport
      (ν := (volume : Measure E)) (α := 2 * s) (by linarith) (by linarith) one_ne_zero
      (Complex.reCLM.contDiff.comp hφ) (hc.comp_left Complex.zero_re)
    have him := memFractionalDirichletDomain_of_contDiff_of_hasCompactSupport
      (ν := (volume : Measure E)) (α := 2 * s) (by linarith) (by linarith) one_ne_zero
      (Complex.imCLM.contDiff.comp hφ) (hc.comp_left Complex.zero_im)
    refine (hre.2.add him.2).congr (.of_forall fun p ↦ ?_)
    by_cases hxy : p.1 = p.2
    · rw [show p = (p.1, p.1) from Prod.ext rfl hxy.symm]
      dsimp only
      rw [magneticDiffFun_diag]
      simp
    · simp only [Pi.add_apply, norm_magneticDiffFun_sq s (0 : E → E) φ hxy,
        magneticPhase_zero_pot, one_mul, ← add_div]
      congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

/-- Smooth compactly supported complex functions supported inside `Ω` belong to
`MagneticFracSobolev Ω s 0` for `0 < s < 1`. -/
def ofCompactSupportZero (hs₀ : 0 < s) (hs₁ : s < 1) {φ : E → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    MagneticFracSobolev Ω s (0 : E → E) :=
  ⟨((hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω).toLp φ,
    by exact memLp_magneticDiffFun_zero_of_compactSupport hs₀ hs₁ hφ hc hsupp _⟩

/-- Almost-everywhere representative of `MagneticFracSobolev.ofCompactSupportZero` on `Ω`. -/
theorem ofCompactSupportZero_toLp_ae (hs₀ : 0 < s) (hs₁ : s < 1) {φ : E → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    (ofCompactSupportZero hs₀ hs₁ hφ hc hsupp).toLp =ᵐ[(volume : Measure E).restrict Ω] φ :=
  MemLp.coeFn_toLp ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω)

/-- Non-vacuity witness: on any nonempty open set `Ω` of a finite-dimensional real inner product
space, `MagneticFracSobolev Ω s 0` contains a nonzero element whenever `0 < s < 1`. -/
theorem exists_nonzero_mem_magneticFracSobolev_zero (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : MagneticFracSobolev Ω s (0 : E → E), u ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let b : ContDiffBump x₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  set φ : E → ℂ := fun y ↦ (b y : ℂ)
  have hφ : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 1))
  have hc : HasCompactSupport φ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsupp : tsupport φ ⊆ Ω := by
    refine (tsupport_comp_subset Complex.ofReal_zero b).trans ?_
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp only [b]; linarith)).trans hr_sub
  refine ⟨ofCompactSupportZero hs₀ hs₁ hφ hc hsupp, fun h0 ↦ ?_⟩
  have hφ0 : φ =ᵐ[volume.restrict Ω] 0 :=
    (ofCompactSupportZero_toLp_ae hs₀ hs₁ hφ hc hsupp).symm.trans
      ((by rw [h0, toLp_zero] :
          (ofCompactSupportZero hs₀ hs₁ hφ hc hsupp).toLp =ᵐ[volume.restrict Ω]
            (0 : Lp ℂ 2 (volume.restrict Ω))).trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)))
  have hpos_vol : 0 < (volume.restrict Ω) (ball x₀ (r / 4)) := by
    rw [Measure.restrict_apply isOpen_ball.measurableSet,
      inter_eq_left.mpr ((ball_subset_ball (by linarith)).trans hr_sub)]
    exact measure_ball_pos volume x₀ (by positivity)
  have hnull : (volume.restrict Ω) (ball x₀ (r / 4)) = 0 :=
    measure_mono_null (fun y hy ↦ by
      simp [φ, b.one_of_mem_closedBall (by simpa [b] using ball_subset_closedBall hy)])
      (ae_iff.mp hφ0)
  exact hpos_vol.ne' hnull

end MagneticFracSobolev

end MagneticFracSobolevSpace

section MagneticFracLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Truncated magnetic fractional Laplacian at level `ε > 0`:
`(-Δ)_{A, ε}^s u(x) = 2 ∫_{E \ B(x, ε)} (u(x) - Φ_A(x, y) u(y)) / ‖x - y‖^{n + 2s} dy`. -/
def magneticFracLaplacianEps (s : ℝ) (A : E → E) (u : E → ℂ) (ε : ℝ) (x : E) : ℂ :=
  (2 : ℂ) * ∫ y in (Metric.ball x ε)ᶜ,
    (u x - magneticPhase A x y * u y) /
      ((‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)

/-- Definitional formula for `PaperLib.MagneticSobolev.magneticFracLaplacianEps`. -/
theorem magneticFracLaplacianEps_def (s : ℝ) (A : E → E) (u : E → ℂ) (ε : ℝ) (x : E) :
    magneticFracLaplacianEps s A u ε x =
      (2 : ℂ) * ∫ y in (Metric.ball x ε)ᶜ,
        (u x - magneticPhase A x y * u y) /
          ((‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ) := by rfl

/-- Pointwise magnetic fractional Laplacian via the symmetric second-difference integral:
`(-Δ)_A^s u(x) = ∫ (2 u(x) - Φ_A(x, x + h) u(x + h) - Φ_A(x, x - h) u(x - h)) / ‖h‖^{n + 2s}`. -/
def magneticFracLaplacian (s : ℝ) (A : E → E) (u : E → ℂ) (x : E) : ℂ :=
  ∫ h : E,
    (2 * u x - magneticPhase A x (x + h) * u (x + h) -
      magneticPhase A x (x - h) * u (x - h)) /
      ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)

/-- Definitional formula for `PaperLib.MagneticSobolev.magneticFracLaplacian`. -/
theorem magneticFracLaplacian_def (s : ℝ) (A : E → E) (u : E → ℂ) (x : E) :
    magneticFracLaplacian s A u x =
      ∫ h : E,
        (2 * u x - magneticPhase A x (x + h) * u (x + h) -
          magneticPhase A x (x - h) * u (x - h)) /
          ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ) := by rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_second_diff_le_of_contDiff_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : E → F} (hφ : ContDiff ℝ 2 φ) {x h : E} {M : ℝ}
    (hbdd : ∀ y ∈ closedBall x ‖h‖, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M) :
    ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ ≤ 2 * M * ‖h‖ ^ 2 := by
  let g : ℝ → F := fun t ↦ φ (x + t • h) + φ (x - t • h) - (2 : ℝ) • φ x
  let g' : ℝ → F := fun t ↦ (fderiv ℝ φ (x + t • h) - fderiv ℝ φ (x - t • h)) h
  have hφ_diff := hφ.differentiable (by simp)
  have hfd_diff := (hφ.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable (by simp)
  have hdiff : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ x + u • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun u : ℝ ↦ x - u • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hder : (fderiv ℝ φ (x + t • h)) h + (fderiv ℝ φ (x - t • h)) (-h) = g' t := by
      simp [g', sub_eq_add_neg]
    rw [← hder]
    exact ((hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t h1).add
      (hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t h2)).sub_const ((2 : ℝ) • φ x)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M * ‖h‖ ^ 2 := fun t ht ↦ by
    have hseg : ∀ y ∈ closedBall x ‖h‖, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M := fun y hy ↦ by
      have hn : ‖iteratedFDeriv ℝ 1 (fderiv ℝ φ) y‖ = ‖iteratedFDeriv ℝ 2 φ y‖ :=
        norm_iteratedFDeriv_fderiv
      rw [norm_iteratedFDeriv_one] at hn; exact hn ▸ hbdd y hy
    have hmem1 : x + t • h ∈ closedBall x ‖h‖ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    have hmem2 : x - t • h ∈ closedBall x ‖h‖ := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    have hmv := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ ↦ hfd_diff.differentiableAt) hseg hmem2 hmem1
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      rw [show (x + t • h) - (x - t • h) = (2 * t) • h by module, norm_smul,
        Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbdd x (mem_closedBall_self (norm_nonneg h)))
    calc ‖g' t‖ ≤ ‖fderiv ℝ φ (x + t • h) - fderiv ℝ φ (x - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (M * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ := mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (M * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = 2 * M * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hdiff t).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [show g 1 = φ (x + h) + φ (x - h) - (2 : ℝ) • φ x by simp [g],
    show g 0 = 0 by simp [g, two_smul], sub_zero] at hmvt
  simpa using hmvt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_magneticPhase_right {A : E → E} (hA : Continuous A) (x : E) :
    Continuous (fun y : E ↦ magneticPhase A x y) := by simp_rw [magneticPhase_def]; fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_near_second_diff_bound {A : E → E} (hA : ContDiff ℝ 1 A) {u : E → ℂ}
    (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) (x : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ ball (0 : E) 1,
      ‖2 * u x - magneticPhase A x (x + h) * u (x + h) -
        magneticPhase A x (x - h) * u (x - h)‖ ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨U₀, hU₀⟩ := hu.continuous.bounded_above_of_compact_support hc
  have hU₀_nn : 0 ≤ U₀ := (norm_nonneg (u 0)).trans (hU₀ 0)
  let φ₀ : E → ℂ := fun h ↦ Complex.exp (((-⟪h, A x⟫_ℝ : ℝ) : ℂ) * Complex.I) * u (x + h)
  have hφ₀_c2 : ContDiff ℝ 2 φ₀ := by
    have hlin : ContDiff ℝ 2 (fun h : E ↦ -⟪h, A x⟫_ℝ) := by
      simpa only [coe_innerSL_apply, real_inner_comm] using
        ((innerSL ℝ (A x)).contDiff (n := 2)).neg
    exact (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const)).mul
      (hu.comp (contDiff_const.add contDiff_id))
  obtain ⟨M₂, hM₂⟩ := ((isCompact_closedBall (0 : E) 1).image
    (hφ₀_c2.continuous_iteratedFDeriv (m := 2) le_rfl)).isBounded.exists_norm_le
  have hM₂_nn : 0 ≤ M₂ :=
    (norm_nonneg _).trans (hM₂ _ (mem_image_of_mem _ (mem_closedBall_self zero_le_one)))
  obtain ⟨LA, hLA⟩ := ((isCompact_closedBall x (1 / 2)).image
    (hA.continuous_fderiv (by norm_num))).isBounded.exists_norm_le
  have hLA_nn : 0 ≤ LA :=
    (norm_nonneg _).trans (hLA _ (mem_image_of_mem _ (mem_closedBall_self (by norm_num))))
  have hA_diff := hA.differentiable (by simp)
  have hA_lip : ∀ h ∈ closedBall (0 : E) 1, ‖A (x + (1 / 2 : ℝ) • h) - A x‖ ≤ LA * ‖h‖ := by
    intro h hh
    have hmem1 : x + (1 / 2 : ℝ) • h ∈ closedBall x (1 / 2) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      linarith [show ‖h‖ ≤ 1 from by simpa [mem_closedBall, dist_zero_right] using hh]
    have hmv := (convex_closedBall x (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ ↦ hA_diff.differentiableAt) (fun y hy ↦ hLA _ (mem_image_of_mem _ hy))
      (mem_closedBall_self (by norm_num)) hmem1
    rw [show ‖(x + (1 / 2 : ℝ) • h) - x‖ = (1 / 2 : ℝ) * ‖h‖ by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]] at hmv
    nlinarith [norm_nonneg h]
  have hdiff_pt : ∀ w ∈ closedBall (0 : E) 1,
      ‖magneticPhase A x (x + w) * u (x + w) - φ₀ w‖ ≤ LA * U₀ * ‖w‖ ^ 2 := fun w hw ↦ by
    have hw1 : magneticPhase A x (x + w) =
        Complex.exp (((-⟪w, A (x + (1 / 2 : ℝ) • w)⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      rw [magneticPhase_def]; congr 2
      have hmid_w : (1 / 2 : ℝ) • (x + (x + w)) = x + (1 / 2 : ℝ) • w := by
        rw [← add_assoc, ← two_smul ℝ x, smul_add, smul_smul]; norm_num
      rw [show x - (x + w) = -w by abel, hmid_w, inner_neg_left]
    rw [hw1, show φ₀ w = Complex.exp (((-⟪w, A x⟫_ℝ : ℝ) : ℂ) * Complex.I) * u (x + w) from rfl,
      ← sub_mul, norm_mul]
    set θ₁ : ℝ := -⟪w, A (x + (1 / 2 : ℝ) • w)⟫_ℝ
    set θ₂ : ℝ := -⟪w, A x⟫_ℝ
    have hfactor : Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
        Complex.exp ((θ₂ : ℂ) * Complex.I) *
          (Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    have hphase_diff : ‖Complex.exp ((θ₁ : ℂ) * Complex.I) -
        Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ LA * ‖w‖ ^ 2 := by
      rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
      refine (norm_one_sub_cexp_ofReal_mul_I_le (θ₁ - θ₂)).trans ?_
      rw [show θ₁ - θ₂ = -⟪w, A (x + (1 / 2 : ℝ) • w) - A x⟫_ℝ by
        simp only [θ₁, θ₂, inner_sub_right]; ring, abs_neg]
      calc |⟪w, A (x + (1 / 2 : ℝ) • w) - A x⟫_ℝ|
          ≤ ‖w‖ * ‖A (x + (1 / 2 : ℝ) • w) - A x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖w‖ * (LA * ‖w‖) := mul_le_mul_of_nonneg_left (hA_lip w hw) (norm_nonneg w)
        _ = LA * ‖w‖ ^ 2 := by ring
    calc _ ≤ (LA * ‖w‖ ^ 2) * U₀ := mul_le_mul hphase_diff (hU₀ _) (norm_nonneg _) (by positivity)
      _ = LA * U₀ * ‖w‖ ^ 2 := by ring
  refine ⟨2 * M₂ + 2 * LA * U₀, by positivity, fun h hh ↦ ?_⟩
  have hh_cb : h ∈ closedBall (0 : E) 1 := ball_subset_closedBall hh
  have hh_neg_cb : -h ∈ closedBall (0 : E) 1 := by
    simpa [mem_closedBall, dist_zero_right, norm_neg] using hh_cb
  have hsec : ‖φ₀ h + φ₀ (-h) - (2 : ℝ) • φ₀ 0‖ ≤ 2 * M₂ * ‖h‖ ^ 2 := by
    have hsub_cb := closedBall_subset_closedBall (x := (0 : E)) (mem_closedBall_zero_iff.mp hh_cb)
    simpa using norm_second_diff_le_of_contDiff_two hφ₀_c2 (x := (0 : E)) (h := h)
      fun y hy ↦ hM₂ _ (mem_image_of_mem _ (hsub_cb hy))
  have hdecomp : 2 * u x - magneticPhase A x (x + h) * u (x + h) -
      magneticPhase A x (x - h) * u (x - h) =
      -(φ₀ h + φ₀ (-h) - (2 : ℝ) • φ₀ 0) -
        (magneticPhase A x (x + h) * u (x + h) - φ₀ h) -
        (magneticPhase A x (x - h) * u (x - h) - φ₀ (-h)) := by
    rw [show (2 : ℝ) • φ₀ 0 = 2 * u x by simp [φ₀, Complex.real_smul]]; ring
  have h1 := hdiff_pt h hh_cb; have h2 := hdiff_pt (-h) hh_neg_cb
  rw [← sub_eq_add_neg x h, norm_neg] at h2
  calc ‖2 * u x - magneticPhase A x (x + h) * u (x + h) -
        magneticPhase A x (x - h) * u (x - h)‖
      ≤ ‖-(φ₀ h + φ₀ (-h) - (2 : ℝ) • φ₀ 0) -
          (magneticPhase A x (x + h) * u (x + h) - φ₀ h)‖ +
        ‖magneticPhase A x (x - h) * u (x - h) - φ₀ (-h)‖ := by rw [hdecomp]; exact norm_sub_le _ _
    _ ≤ ‖-(φ₀ h + φ₀ (-h) - (2 : ℝ) • φ₀ 0)‖ +
        ‖magneticPhase A x (x + h) * u (x + h) - φ₀ h‖ +
        ‖magneticPhase A x (x - h) * u (x - h) - φ₀ (-h)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (2 * M₂ + 2 * LA * U₀) * ‖h‖ ^ 2 := by rw [norm_neg]; linarith

/-- For `0 < s < 1`, `A ∈ C^1`, and `u ∈ C^2_c`, the symmetric second-difference integrand of
`PaperLib.MagneticSobolev.magneticFracLaplacian s A u x` is Lebesgue integrable at every `x : E`.
-/
theorem integrable_magneticFracLaplacian_integrand {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {A : E → E} (hA : ContDiff ℝ 1 A) {u : E → ℂ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) (x : E) :
    Integrable (fun h : E ↦
      (2 * u x - magneticPhase A x (x + h) * u (x + h) -
        magneticPhase A x (x - h) * u (x - h)) /
        ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)) volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by positivity
  set H : E → ℂ := fun h ↦
    (2 * u x - magneticPhase A x (x + h) * u (x + h) -
      magneticPhase A x (x - h) * u (x - h)) / ((‖h‖ ^ α : ℝ) : ℂ)
  have hphi_cont := continuous_magneticPhase_right hA.continuous x
  have hmeas_num : Continuous (fun h : E ↦
      2 * u x - magneticPhase A x (x + h) * u (x + h) -
        magneticPhase A x (x - h) * u (x - h)) :=
    (continuous_const.sub ((hphi_cont.comp (continuous_const.add continuous_id)).mul
      (hu.continuous.comp (continuous_const.add continuous_id)))).sub
      ((hphi_cont.comp (continuous_const.sub continuous_id)).mul
        (hu.continuous.comp (continuous_const.sub continuous_id)))
  have hH_meas : AEStronglyMeasurable H volume :=
    (hmeas_num.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_norm.pow_const α)).inv.aestronglyMeasurable).congr
      (.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : H = 0 := by
      ext h; have hh0 : h = 0 := Subsingleton.elim h 0; subst hh0
      simp [H, Real.zero_rpow hα_pos.ne']
    simp [H, hzero]
  · have hball_int : IntegrableOn (fun h : E ↦ ‖h‖ ^ (2 - α)) (ball (0 : E) 1) volume :=
      TauCeti.integrableOn_norm_rpow_ball (by dsimp only [α]; linarith)
    have hcompl_int : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (ball (0 : E) 1)ᶜ volume :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (s := -α) (R := 1 / 2) (by norm_num)).mpr (by dsimp only [α]; linarith)).mono_set
        (compl_subset_compl.mpr (closedBall_subset_ball (by norm_num)))
    obtain ⟨U₀, hU₀⟩ := hu.continuous.bounded_above_of_compact_support hc
    obtain ⟨C_near, hC_nn, hC_near⟩ := exists_near_second_diff_bound hA hu hc x
    have hnear : ∀ h ∈ ball (0 : E) 1, ‖H h‖ ≤ C_near * ‖h‖ ^ (2 - α) := fun h hh ↦ by
      by_cases h0 : h = 0
      · subst h0; simp only [H, norm_zero, Real.zero_rpow hα_pos.ne', Complex.ofReal_zero,
          div_zero]; positivity
      · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
        dsimp only [H]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnp.le _)]
        calc ‖_‖ / ‖h‖ ^ α ≤ (C_near * ‖h‖ ^ 2) / ‖h‖ ^ α := by gcongr; exact hC_near h hh
          _ = C_near * (‖h‖ ^ (2 : ℝ) / ‖h‖ ^ α) := by rw [Real.rpow_two, mul_div_assoc]
          _ = C_near * ‖h‖ ^ (2 - α) := by rw [← Real.rpow_sub hnp]
    have hfar : ∀ h ∈ (ball (0 : E) 1)ᶜ, ‖H h‖ ≤ (4 * U₀) * ‖h‖ ^ (-α) := fun h _ ↦ by
      have hnum : ‖2 * u x - magneticPhase A x (x + h) * u (x + h) -
          magneticPhase A x (x - h) * u (x - h)‖ ≤ 4 * U₀ := by
        calc _ ≤ ‖2 * u x - magneticPhase A x (x + h) * u (x + h)‖ +
              ‖magneticPhase A x (x - h) * u (x - h)‖ := norm_sub_le _ _
          _ ≤ ‖2 * u x‖ + ‖magneticPhase A x (x + h) * u (x + h)‖ +
              ‖magneticPhase A x (x - h) * u (x - h)‖ := by gcongr; exact norm_sub_le _ _
          _ = 2 * ‖u x‖ + ‖u (x + h)‖ + ‖u (x - h)‖ := by
              simp only [norm_mul, norm_magneticPhase, one_mul, Complex.norm_ofNat]
          _ ≤ 4 * U₀ := by linarith [hU₀ x, hU₀ (x + h), hU₀ (x - h)]
      dsimp only [H]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
      calc ‖_‖ / ‖h‖ ^ α ≤ (4 * U₀) / ‖h‖ ^ α := by gcongr
        _ = (4 * U₀) * ‖h‖ ^ (-α) := by rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg h)]
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
    exact IntegrableOn.union
      ((hball_int.const_mul C_near).mono' hH_meas.restrict
        ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall hnear)))
      ((hcompl_int.const_mul (4 * U₀)).mono' hH_meas.restrict
        ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall hfar)))

/-- Principal-value convergence of `PaperLib.MagneticSobolev.magneticFracLaplacianEps` as `ε → 0⁺`
to `PaperLib.MagneticSobolev.magneticFracLaplacian` for `0 < s < 1`, `A ∈ C^1`, and `u ∈ C^2_c`. -/
theorem tendsto_magneticFracLaplacianEps {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {A : E → E} (hA : ContDiff ℝ 1 A) {u : E → ℂ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) (x : E) :
    Tendsto (fun ε ↦ magneticFracLaplacianEps s A u ε x) (𝓝[>] 0)
      (𝓝 (magneticFracLaplacian s A u x)) := by
  have hint := integrable_magneticFracLaplacian_integrand hs₀ hs₁ hA hu hc x
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : magneticFracLaplacian s A u x = 0 := by
      rw [magneticFracLaplacian_def]; refine integral_eq_zero_of_ae (.of_forall fun h ↦ ?_)
      have hh0 : h = 0 := Subsingleton.elim h 0; subst hh0
      simp [Real.zero_rpow (by positivity : (Module.finrank ℝ E : ℝ) + 2 * s ≠ 0)]
    have hev : (fun ε ↦ magneticFracLaplacianEps s A u ε x) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hempty : (Metric.ball x ε)ᶜ = ∅ := by
        ext y; simp only [mem_compl_iff, mem_ball, mem_empty_iff_false, iff_false, not_not,
          Subsingleton.elim y x, dist_self]; exact hε
      simp [magneticFracLaplacianEps_def, hempty]
    exact hzero ▸ tendsto_const_nhds.congr' hev.symm
  · set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
    set H : E → ℂ := fun h ↦
      (2 * u x - magneticPhase A x (x + h) * u (x + h) -
        magneticPhase A x (x - h) * u (x - h)) / ((‖h‖ ^ α : ℝ) : ℂ)
    have hcompl_int : ∀ {ε : ℝ}, 0 < ε →
        IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (ball (0 : E) ε)ᶜ volume := fun {ε} hε ↦
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (s := -α) (R := ε / 2) (by linarith)).mpr (by dsimp only [α]; linarith)).mono_set
        (compl_subset_compl.mpr (closedBall_subset_ball (by linarith)))
    obtain ⟨U₀, hU₀⟩ := hu.continuous.bounded_above_of_compact_support hc
    have hphi_cont := continuous_magneticPhase_right hA.continuous x
    have hev : (fun ε ↦ magneticFracLaplacianEps s A u ε x) =ᶠ[𝓝[>] 0]
        fun ε ↦ ∫ h : E, ((ball (0 : E) ε)ᶜ).indicator H h := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      set F : E → ℂ := fun y ↦ (u x - magneticPhase A x y * u y) / ((‖x - y‖ ^ α : ℝ) : ℂ)
      set Gpos : E → ℂ :=
        fun h ↦ (u x - magneticPhase A x (x + h) * u (x + h)) / ((‖h‖ ^ α : ℝ) : ℂ)
      set Gneg : E → ℂ :=
        fun h ↦ (u x - magneticPhase A x (x - h) * u (x - h)) / ((‖h‖ ^ α : ℝ) : ℂ)
      have hG_int : ∀ {g : E → E}, Continuous g →
          IntegrableOn (fun h : E ↦
            (u x - magneticPhase A x (g h) * u (g h)) / ((‖h‖ ^ α : ℝ) : ℂ))
            (ball (0 : E) ε)ᶜ volume := fun {g} hg ↦ by
        have hm1 : Continuous (fun h : E ↦ u x - magneticPhase A x (g h) * u (g h)) :=
          continuous_const.sub ((hphi_cont.comp hg).mul (hu.continuous.comp hg))
        have hm2 : Measurable (fun h : E ↦ (((‖h‖ ^ α : ℝ) : ℂ))⁻¹) :=
          (Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const α)).inv
        have hm : AEStronglyMeasurable (fun h : E ↦
            (u x - magneticPhase A x (g h) * u (g h)) / ((‖h‖ ^ α : ℝ) : ℂ))
            (volume.restrict (ball (0 : E) ε)ᶜ) :=
          ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
            (.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)).restrict
        refine ((hcompl_int hε).const_mul (‖u x‖ + U₀)).mono' hm
          ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr
            (.of_forall fun h _ ↦ ?_))
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _),
          div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg h)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg h) _)
        calc _ ≤ ‖u x‖ + ‖magneticPhase A x (g h) * u (g h)‖ := norm_sub_le _ _
          _ ≤ ‖u x‖ + U₀ := by rw [norm_mul, norm_magneticPhase, one_mul]; gcongr; exact hU₀ _
      have heq_pos : ∫ y in (ball x ε)ᶜ, F y = ∫ h in (ball (0 : E) ε)ᶜ, Gpos h := by
        have hpre : (fun h : E ↦ x + h) ⁻¹' (ball x ε)ᶜ = (ball (0 : E) ε)ᶜ := by
          ext h; simp [mem_ball, dist_eq_norm]
        rw [← ((measurePreserving_add_left (volume : Measure E) x).setIntegral_preimage_emb
          (MeasurableEquiv.addLeft x : E ≃ᵐ E).measurableEmbedding F (ball x ε)ᶜ), hpre]
        exact setIntegral_congr_ae isOpen_ball.isClosed_compl.measurableSet
          (.of_forall fun h _ ↦ by simp [F, Gpos, sub_add_cancel_left, norm_neg])
      have heq_neg : ∫ y in (ball x ε)ᶜ, F y = ∫ h in (ball (0 : E) ε)ᶜ, Gneg h := by
        have hpre : (fun h : E ↦ x - h) ⁻¹' (ball x ε)ᶜ = (ball (0 : E) ε)ᶜ := by
          ext h; simp [mem_ball, dist_eq_norm]
        rw [← (((volume : Measure E).measurePreserving_sub_left x).setIntegral_preimage_emb
          (MeasurableEquiv.subLeft x : E ≃ᵐ E).measurableEmbedding F (ball x ε)ᶜ), hpre]
        exact setIntegral_congr_ae isOpen_ball.isClosed_compl.measurableSet
          (.of_forall fun h _ ↦ by simp [F, Gneg])
      have hsum : (2 : ℂ) * ∫ y in (ball x ε)ᶜ, F y = ∫ h in (ball (0 : E) ε)ᶜ, H h := by
        calc (2 : ℂ) * ∫ y in (ball x ε)ᶜ, F y
            = (∫ y in (ball x ε)ᶜ, F y) + (∫ y in (ball x ε)ᶜ, F y) := two_mul _
          _ = (∫ h in (ball (0 : E) ε)ᶜ, Gpos h) + (∫ h in (ball (0 : E) ε)ᶜ, Gneg h) := by
              rw [← heq_pos, ← heq_neg]
          _ = ∫ h in (ball (0 : E) ε)ᶜ, (Gpos h + Gneg h) :=
              (integral_add (hG_int (continuous_const.add continuous_id))
                (hG_int (continuous_const.sub continuous_id))).symm
          _ = ∫ h in (ball (0 : E) ε)ᶜ, H h := setIntegral_congr_ae
              isOpen_ball.isClosed_compl.measurableSet
              (.of_forall fun h _ ↦ by simp only [Gpos, Gneg, H, ← add_div]; congr 1; ring)
      rw [magneticFracLaplacianEps_def, show (∫ y in (ball x ε)ᶜ, _) = ∫ y in (ball x ε)ᶜ, F y
        from rfl, hsum, ← integral_indicator isOpen_ball.isClosed_compl.measurableSet]
    refine Filter.Tendsto.congr' hev.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun h ↦ ‖H h‖) ?_ ?_ hint.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact hint.aestronglyMeasurable.indicator isOpen_ball.isClosed_compl.measurableSet
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine .of_forall fun h ↦ ?_; by_cases hh : h ∈ (ball (0 : E) ε)ᶜ <;> simp [indicator, hh]
    · have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
      refine hzero_ae.mono fun h hh ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hh)] with ε hε
      rw [indicator_of_mem (by rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact hε.2.le)]

/-- When `A = 0`, `TauCeti.RealFracSobolev.fracLaplacianPointwiseC` agrees with
`PaperLib.MagneticSobolev.magneticFracLaplacian s 0 u x` up to the classical normalizing constant
`c_{n, 2s} / 2`. -/
theorem fracLaplacianPointwiseC_eq_const_mul_magneticFracLaplacian_zero
    (s : ℝ) (u : E → ℂ) (x : E) :
    TauCeti.RealFracSobolev.fracLaplacianPointwiseC s u x =
      ((_root_.MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2 : ℝ) : ℂ) *
        magneticFracLaplacian s 0 u x := by
  rw [TauCeti.RealFracSobolev.fracLaplacianPointwiseC_def, magneticFracLaplacian_def]
  have heq : (fun h : E ↦
      (2 * u x - magneticPhase (0 : E → E) x (x + h) * u (x + h) -
        magneticPhase (0 : E → E) x (x - h) * u (x - h)) /
        ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)) =
      fun h : E ↦ -((u (x + h) + u (x - h) - 2 * u x) /
        ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)) := by
    ext h; simp only [magneticPhase_zero_pot, one_mul, ← neg_div]; congr 1; ring
  rw [heq, integral_neg]; ring

end MagneticFracLaplacian

end PaperLib.MagneticSobolev
