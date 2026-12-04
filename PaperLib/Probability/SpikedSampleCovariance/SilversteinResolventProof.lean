module

public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations

import PaperLib.Probability.SpikedSampleCovariance.SilversteinResolventCore
import PaperLib.Probability.SpikedSampleCovariance.SilversteinFixedPop
import PaperLib.Probability.SpikedSampleCovariance.SilversteinResidualBound
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.RankBound
import TauCeti.Analysis.Matrix.SpectralMeasure.RankPerturbation
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Proof of Limiting Spectral Distribution for Independent PSD Product Ensembles

This module proves
`ProbabilityTheory.independentPSDProduct_hasLimitingSpectralDistributionInProb_proof`,
establishing in-probability weak convergence of the empirical spectral distribution of
`Matrix.anisotropicSampleCovariance (T k ω) (Z k ω)` to `generalizedMarchenkoPasturMeasure c H`
for any independent random PSD product ensemble.

The proof combines:
1. Subsequence-of-subsequence diagonalization from pointwise in-probability convergence of
   resolvent transforms on `ℂ⁺` to `HasLimitingSpectralDistributionInProb`;
2. Spectral truncation `truncPSD M` of the random population factor `T k` at
   `M = upperSupportEdge H + 1`, with rank-perturbation error bounds on both population CDFs and
   sample resolvent transforms;
3. Joint measurability via `TauCeti.measurable_matrix_cfc` and Tonelli conditioning on `T_{k,M}`
   using `IndepFun (T k) (Z k) P`, reducing the conditional tail probability to the fixed-population
   quantitative Silverstein residual bound (`norm_silverstein_residual_fixedPop_le`), `L²` bounded-
   differences concentration (`integral_norm_companion_sub_mean_sq_le`), finite-grid Lipschitz
   integral comparison (`norm_integral_sub_integral_le_of_grid`), and global quantitative
   Silverstein stability (`exists_silverstein_stability_const`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixOrder ENNReal ComplexConjugate

namespace ProbabilityTheory

/-! ### Section 1: Resolvent-transform convergence in probability implies LSD in probability -/

section ResolventToLSD

private lemma exists_strictMono_ae_tendsto_forall
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [PseudoEMetricSpace E]
    {f : ℕ → ℕ → Ω → E} {g : ℕ → E}
    (h : ∀ m, TendstoInMeasure P (f m) atTop (fun _ ↦ g m))
    {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∃ ns' : ℕ → ℕ, StrictMono ns' ∧
      ∀ m, ∀ᵐ ω ∂P, Tendsto (fun i ↦ f m (ns (ns' i)) ω) atTop (𝓝 (g m)) := by
  let step : ∀ (m : ℕ) (prev : {u : ℕ → ℕ // StrictMono u}),
      {u : ℕ → ℕ // StrictMono u ∧ (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ u = prev.1 ∘ ψ) ∧
        ∀ᵐ ω ∂P, Tendsto (fun i ↦ f m (ns (u i)) ω) atTop (𝓝 (g m))} :=
    fun m prev ↦ by
      have hsub := ((h m).comp (hns.comp prev.2).tendsto_atTop).exists_seq_tendsto_ae
      exact ⟨prev.1 ∘ hsub.choose, prev.2.comp hsub.choose_spec.1,
        ⟨hsub.choose, hsub.choose_spec.1, rfl⟩, hsub.choose_spec.2⟩
  let seq : ℕ → {u : ℕ → ℕ // StrictMono u} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦ ⟨(step m prev).1, (step m prev).2.1⟩
  have hstep_fac (m : ℕ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (seq (m + 1)).1 = (seq m).1 ∘ ψ :=
    (step m (seq m)).2.2.1
  have hstep_ae (m : ℕ) :
      ∀ᵐ ω ∂P, Tendsto (fun i ↦ f m (ns ((seq (m + 1)).1 i)) ω) atTop (𝓝 (g m)) :=
    (step m (seq m)).2.2.2
  let diag : ℕ → ℕ := fun i ↦ (seq (i + 1)).1 i
  have hdiag_mono : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    obtain ⟨ψ, hψ, hfac⟩ := hstep_fac (i + 1)
    change (seq (i + 1)).1 i < (seq (i + 2)).1 (i + 1)
    rw [hfac, Function.comp_apply]
    exact (seq (i + 1)).2 ((Nat.lt_succ_self i).trans_le (hψ.id_le (i + 1)))
  have hfac_add (m : ℕ) : ∀ d : ℕ, ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (seq (m + 1 + d)).1 = (seq (m + 1)).1 ∘ χ := by
    intro d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨χ₁, hχ₁, h1⟩ := ih
      obtain ⟨ψ, hψ, h2⟩ := hstep_fac (m + 1 + d)
      refine ⟨χ₁ ∘ ψ, hχ₁.comp hψ, ?_⟩
      change (seq ((m + 1 + d) + 1)).1 = _
      rw [h2, h1]
      rfl
  refine ⟨diag, hdiag_mono, fun m ↦ ?_⟩
  choose χ hχ_mono hχ_eq using hfac_add m
  let η : ℕ → ℕ := fun i ↦ if m ≤ i then χ (i - m) i else 0
  have hη_atTop : Tendsto η atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop m] with i hi
    simp only [η, hi, ↓reduceIte]
    exact (hχ_mono (i - m)).id_le i
  have hdiag_eq (i : ℕ) (hi : m ≤ i) : diag i = (seq (m + 1)).1 (η i) := by
    simp only [η, hi, ↓reduceIte, diag]
    have hidx : i + 1 = m + 1 + (i - m) := by omega
    rw [hidx, hχ_eq (i - m), Function.comp_apply]
  filter_upwards [hstep_ae m] with ω hω
  refine (hω.comp hη_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop m] with i hi
  simp only [Function.comp_apply, hdiag_eq i hi]

private lemma hasLimitingSpectralDistributionInProb_of_tendstoInMeasure_resolventTransform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    (hA : ∀ k ω, (A k ω).IsHermitian)
    (hMeas : ∀ k i j, AEStronglyMeasurable (fun ω ↦ A k ω i j) P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hRes : ∀ z : ℂ, 0 < z.im →
      TendstoInMeasure P
        (fun k ω ↦ resolventTransform ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) z)
        atTop (fun _ ↦ resolventTransform μ z)) :
    HasLimitingSpectralDistributionInProb P hA μ := by
  rw [hasLimitingSpectralDistributionInProb_iff]
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  rw [exists_seq_tendstoInMeasure_atTop_iff
    (fun k ↦ aestronglyMeasurable_cdf_spectralMeasure (hA k) (hMeas k) x)]
  intro ns hns
  obtain ⟨D, hDsub, hDc, hDcl⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {z : ℂ | 0 < z.im}).exists_countable_dense_subset
  have hDne : D.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hI : Complex.I ∈ ({z : ℂ | 0 < z.im} : Set ℂ) := by simp
    have hcl := hDcl hI
    rw [hempty, closure_empty] at hcl
    exact hcl
  obtain ⟨s, hs⟩ := hDc.exists_eq_range hDne
  have hs_im (m : ℕ) : 0 < (s m).im := hDsub (by rw [hs]; exact Set.mem_range_self m)
  obtain ⟨ns', hns', hae_m⟩ := exists_strictMono_ae_tendsto_forall
    (f := fun m k ω ↦ resolventTransform ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) (s m))
    (g := fun m ↦ resolventTransform μ (s m))
    (fun m ↦ hRes (s m) (hs_im m)) hns
  have hae_D : ∀ z ∈ D, ∀ᵐ ω ∂P,
      Tendsto (fun i ↦ resolventTransform
        (((A (ns (ns' i)) ω).spectralMeasure (hA (ns (ns' i)) ω) : ProbabilityMeasure ℝ) :
          Measure ℝ) z) atTop
        (𝓝 (resolventTransform
          ((⟨μ, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) z)) := by
    intro z hz
    rw [hs] at hz
    obtain ⟨m, rfl⟩ := hz
    exact hae_m m
  have hae_weak : ∀ᵐ ω ∂P,
      Tendsto (fun i ↦ (A (ns (ns' i)) ω).spectralMeasure (hA (ns (ns' i)) ω))
        atTop (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
    ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform_of_subset_closure
      hDc hDcl hae_D
  refine ⟨ns', hns', ?_⟩
  have hx_cont : ContinuousAt (cdf ((⟨μ, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) x :=
    (Measure.continuousAt_cdf_iff μ x).mpr hx
  filter_upwards [hae_weak] with ω hω
  exact ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hω hx_cont

end ResolventToLSD

/-! ### Section 2: Spectral truncation, rank perturbation bounds, and joint measurability -/

section SpectralTruncation

private def truncFun (M x : ℝ) : ℝ := min (max x 0) M

private lemma continuous_truncFun (M : ℝ) : Continuous (truncFun M) :=
  (continuous_id.max continuous_const).min continuous_const

private lemma truncFun_nonneg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ truncFun M x :=
  le_min (le_max_right x 0) hM

private lemma truncFun_le (M x : ℝ) : truncFun M x ≤ M :=
  min_le_right _ _

private lemma truncFun_eq_self {M x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) : truncFun M x = x := by
  simp only [truncFun, max_eq_left hx0, min_eq_left hxM]

private noncomputable def truncPSD {p : ℕ} (M : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  cfc (truncFun M) A

private lemma measurable_truncPSD {p : ℕ} (M : ℝ) :
    Measurable (truncPSD (p := p) M) :=
  TauCeti.measurable_matrix_cfc (continuous_truncFun M)

private lemma truncPSD_eq_conj {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    (M : ℝ) :
    truncPSD M A =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal (truncFun M ∘ hA.eigenvalues)) := by
  simpa [truncPSD, Matrix.IsHermitian.cfc] using hA.cfc_eq (truncFun M)

private lemma posSemidef_truncPSD {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hM : 0 ≤ M) : (truncPSD M A).PosSemidef := by
  rw [truncPSD_eq_conj hA.isHermitian M, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ truncFun_nonneg hM _).mul_mul_conjTranspose_same
    _

private lemma l2_opNorm_truncPSD_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hM : 0 ≤ M) : open scoped Matrix.Norms.L2Operator in ‖truncPSD M A‖ ≤ M := by
  open scoped Matrix.Norms.L2Operator in
  rw [truncPSD_eq_conj hA.isHermitian M, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ ?_
  rw [Function.comp_apply, Real.norm_of_nonneg (truncFun_nonneg hM _)]
  exact truncFun_le M _

private lemma cfc_sqrt_eq_conj {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt A =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal (Real.sqrt ∘ hA.isHermitian.eigenvalues)) := by
  let B := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hA.isHermitian.eigenvectorUnitary
    (Matrix.diagonal (Real.sqrt ∘ hA.isHermitian.eigenvalues))
  have hB_psd : B.PosSemidef := by
    dsimp only [B]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      Real.sqrt_nonneg _).mul_mul_conjTranspose_same _
  refine (CFC.sqrt_eq_iff A B hA.nonneg hB_psd.nonneg).mpr ?_
  dsimp only [B]
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i ↦ (Real.sqrt ∘ hA.isHermitian.eigenvalues) i *
      (Real.sqrt ∘ hA.isHermitian.eigenvalues) i) = hA.isHermitian.eigenvalues :=
    funext fun i ↦ Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  rw [hdiag]
  simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.isHermitian.spectral_theorem.symm

private lemma cfc_sqrt_truncPSD_eq_conj {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hM : 0 ≤ M) :
    CFC.sqrt (truncPSD M A) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal (Real.sqrt ∘ truncFun M ∘ hA.isHermitian.eigenvalues)) := by
  let B := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hA.isHermitian.eigenvectorUnitary
    (Matrix.diagonal (Real.sqrt ∘ truncFun M ∘ hA.isHermitian.eigenvalues))
  have hB_psd : B.PosSemidef := by
    dsimp only [B]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      Real.sqrt_nonneg _).mul_mul_conjTranspose_same _
  refine (CFC.sqrt_eq_iff (truncPSD M A) B (posSemidef_truncPSD hA hM).nonneg hB_psd.nonneg).mpr ?_
  dsimp only [B]
  rw [← map_mul, Matrix.diagonal_mul_diagonal, truncPSD_eq_conj hA.isHermitian M]
  congr 1
  exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (truncFun_nonneg hM _))

private lemma cfc_sqrt_eq_cfc_real_sqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : CFC.sqrt A = cfc Real.sqrt A := by
  rw [cfc_sqrt_eq_conj hA, hA.isHermitian.cfc_eq Real.sqrt]
  rfl

private noncomputable def cfcAnisotropic {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  cfc Real.sqrt A * Matrix.sampleCovariance Z * cfc Real.sqrt A

private lemma cfcAnisotropic_eq_of_posSemidef {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    cfcAnisotropic A Z = Matrix.anisotropicSampleCovariance A Z := by
  rw [cfcAnisotropic, Matrix.anisotropicSampleCovariance_def, cfc_sqrt_eq_cfc_real_sqrt hA]

private lemma measurable_cfcAnisotropic {p n : ℕ} :
    Measurable (fun q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      cfcAnisotropic q.1 q.2) := by
  have hS : Measurable (fun q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      cfc Real.sqrt q.1) :=
    (TauCeti.measurable_matrix_cfc Real.continuous_sqrt).comp measurable_fst
  have hSZ : Measurable (fun q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      Matrix.sampleCovariance q.2) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hentry : (fun q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
        Matrix.sampleCovariance q.2 i j) =
        fun q ↦ (1 / (n : ℝ)) * ∑ k : Fin n, q.2 i k * q.2 j k :=
      funext fun q ↦ by
        simp [Matrix.sampleCovariance_apply, Fintype.card_fin, smul_eq_mul, star_trivial]
    rw [hentry]
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hpi (a : Fin p) : Measurable
        (fun q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦ q.2 a k) := by
      have hm1 : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ M a k) :=
        (measurable_pi_apply k).comp (measurable_pi_apply a)
      exact hm1.comp measurable_snd
    exact (hpi i).mul (hpi j)
  have hmat_entry (a b : Fin p) :
      Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M a b) :=
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hmul {f g : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ →
      Matrix (Fin p) (Fin p) ℝ}
      (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x * g x) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp_rw [Matrix.mul_apply]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact ((hmat_entry i k).comp hf).mul ((hmat_entry k j).comp hg)
  exact hmul (hmul hS hSZ) hS

private noncomputable def cfcCompanion {p n : ℕ} (z : ℂ)
    (q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ) : ℂ :=
  ((p : ℂ) / (n : ℂ)) *
    (((p : ℂ)⁻¹) * (((cfcAnisotropic q.1 q.2).map Complex.ofReal - z • 1)⁻¹).trace) +
    (((p : ℂ) / (n : ℂ)) - 1) / z

private lemma measurable_cfcCompanion {p n : ℕ} (z : ℂ) :
    Measurable (cfcCompanion (p := p) (n := n) z) := by
  have hmap : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.map Complex.ofReal) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hsub : Measurable
      (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M - z • (1 : Matrix (Fin p) (Fin p) ℂ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      simp only [Matrix.sub_apply]
      have hMij : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M i j) :=
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      exact hMij.sub measurable_const
  have hinv : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M⁻¹) := by
    have hdet : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.det) := by
      simp_rw [Matrix.det_apply]
      refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
      refine Measurable.const_smul ?_ _
      refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
      exact (measurable_pi_apply i).comp (measurable_pi_apply (σ i))
    have hadj : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.adjugate) := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      have hentry : (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.adjugate i j) =
          fun M ↦ (M.updateRow j (Pi.single i 1)).det :=
        funext fun M ↦ Matrix.adjugate_apply M i j
      rw [hentry]
      refine hdet.comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_)
      by_cases haj : a = j
      · subst haj
        simp only [Matrix.updateRow_self]
        exact measurable_const
      · simp only [Matrix.updateRow_ne haj]
        exact (measurable_pi_apply b).comp (measurable_pi_apply a)
    have hinv_eq : (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M⁻¹) =
        fun M ↦ (M.det)⁻¹ • M.adjugate :=
      funext fun M ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hdet.inv).smul hadj
  have htr : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply i)
  exact (((htr.comp (hinv.comp (hsub.comp (hmap.comp measurable_cfcAnisotropic)))).const_mul
    ((p : ℂ)⁻¹)).const_mul ((p : ℂ) / (n : ℂ))).add measurable_const

private lemma cfcCompanion_eq_of_posSemidef {p n : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    cfcCompanion z (A, Z) =
      ((p : ℂ) / (n : ℂ)) *
        resolventTransform
          ((Matrix.anisotropicSampleCovariance A Z).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance A Z) : Measure ℝ) z +
        (((p : ℂ) / (n : ℂ)) - 1) / z := by
  rw [cfcCompanion, cfcAnisotropic_eq_of_posSemidef hA Z,
    resolventTransform_anisotropic_eq_inv_card_trace A Z hz]

private lemma ae_mem_Icc_spectralMeasure_of_posSemidef_of_l2_opNorm_le {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hAM : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M) :
    ∀ᵐ t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ), t ∈ Icc 0 M := by
  rw [ae_iff]
  have hset : {t : ℝ | ¬ t ∈ Icc 0 M} = (Icc 0 M)ᶜ := rfl
  rw [hset, Matrix.spectralMeasure_apply A hA.isHermitian measurableSet_Icc.compl]
  have hsum0 : ∑ i : Fin p,
      ((Icc 0 M)ᶜ).indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
    have hM_le : hA.isHermitian.eigenvalues i ≤ M := by
      open scoped Matrix.Norms.L2Operator in
      have h1 : ‖hA.isHermitian.eigenvalues i‖ ≤ ‖hA.isHermitian.eigenvalues‖ :=
        norm_le_pi_norm hA.isHermitian.eigenvalues i
      rw [Real.norm_of_nonneg h0, ← hA.isHermitian.l2_opNorm_eq_norm_eigenvalues] at h1
      exact h1.trans hAM
    simp [Set.mem_Icc, h0, hM_le]
  rw [hsum0, mul_zero]

private lemma rank_diagonal_le_card_ne_zero {p : ℕ} (d : Fin p → ℝ) :
    (Matrix.diagonal d).rank ≤ (Finset.univ.filter fun i : Fin p ↦ d i ≠ 0).card := by
  let S : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ d i ≠ 0
  rw [Matrix.rank_eq_finrank_span_cols]
  have hle : Submodule.span ℝ (Set.range (Matrix.diagonal d).col) ≤
      Submodule.span ℝ ((S.image (Matrix.diagonal d).col : Set (Fin p → ℝ))) := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨j, rfl⟩
    by_cases hdj : d j = 0
    · have hcol0 : (Matrix.diagonal d).col j = 0 := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [Matrix.col_apply, hdj]
        · simp [Matrix.col_apply, hij]
      rw [hcol0]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ?_
      exact Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩))
  have hcard : (S.image (Matrix.diagonal d).col : Set (Fin p → ℝ)).toFinset.card ≤ S.card := by
    rw [Finset.toFinset_coe]
    exact Finset.card_image_le
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans hcard)

private lemma rank_conjStarAlgAut_le {p : ℕ}
    (U : Matrix.unitaryGroup (Fin p) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U D).rank ≤ D.rank := by
  rw [Unitary.conjStarAlgAut_apply]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private lemma card_gt_eigenvalues_div_eq {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (M : ℝ) :
    ((Finset.univ.filter fun i : Fin p ↦ M < hA.eigenvalues i).card : ℝ) / (p : ℝ) =
      1 - cdf (A.spectralMeasure hA : Measure ℝ) M := by
  let μ : Measure ℝ := (A.spectralMeasure hA : Measure ℝ)
  have hcompl : μ.real (Ioi M) = 1 - cdf μ M := by
    rw [cdf_eq_real, show Ioi M = (Iic M)ᶜ from Set.compl_Iic.symm,
      probReal_compl_eq_one_sub measurableSet_Iic]
  rw [← hcompl, Measure.real, Matrix.spectralMeasure_apply A hA measurableSet_Ioi, Fintype.card_fin]
  have hsum : ∑ i : Fin p, (Ioi M).indicator (1 : ℝ → ℝ≥0∞) (hA.eigenvalues i) =
      ((Finset.univ.filter fun i : Fin p ↦ M < hA.eigenvalues i).card : ℝ≥0∞) := by
    simp [Set.indicator_apply, Finset.sum_boole]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_inv_mul]

private lemma abs_cdf_truncPSD_sub_le {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |cdf ((truncPSD M A).spectralMeasure (posSemidef_truncPSD hA hM).isHermitian : Measure ℝ) x -
        cdf (A.spectralMeasure hA.isHermitian : Measure ℝ) x| ≤
      1 - cdf (A.spectralMeasure hA.isHermitian : Measure ℝ) M := by
  rw [cdf_eq_real, cdf_eq_real]
  have hrank_le := Matrix.IsHermitian.abs_spectralMeasure_Iic_sub_le_rank_div_card
    (posSemidef_truncPSD hA hM).isHermitian hA.isHermitian x
  simp only [Fintype.card_fin] at hrank_le
  refine hrank_le.trans ?_
  rw [← card_gt_eigenvalues_div_eq hA.isHermitian M]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hneg : (truncPSD M A - A).rank = (A - truncPSD M A).rank := by
    rw [← Matrix.rank_neg, neg_sub]
  rw [hneg]
  have hdiff : A - truncPSD M A =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ hA.isHermitian.eigenvalues i -
          truncFun M (hA.isHermitian.eigenvalues i)) := by
    have hA_spec : A = Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ)
        hA.isHermitian.eigenvectorUnitary (Matrix.diagonal hA.isHermitian.eigenvalues) := by
      simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.isHermitian.spectral_theorem
    rw [truncPSD_eq_conj hA.isHermitian M]
    conv_lhs => arg 1; rw [hA_spec]
    rw [← map_sub, ← Matrix.diagonal_sub]
    rfl
  have hr_nat : (A - truncPSD M A).rank ≤
      (Finset.univ.filter fun i : Fin p ↦ M < hA.isHermitian.eigenvalues i).card := by
    rw [hdiff]
    refine (rank_conjStarAlgAut_le _ _).trans ((rank_diagonal_le_card_ne_zero _).trans ?_)
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hle
    push Not at hle
    exact hi (sub_eq_zero.mpr (truncFun_eq_self (hA.eigenvalues_nonneg i) hle).symm)
  exact_mod_cast hr_nat

private lemma norm_resolventTransform_anisotropic_sub_truncPSD_le {p n : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ)
    {M : ℝ} (hM : 0 ≤ M) {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform
        ((Matrix.anisotropicSampleCovariance A Z).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance A Z) : Measure ℝ) z -
      resolventTransform
        ((Matrix.anisotropicSampleCovariance (truncPSD M A) Z).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance (truncPSD M A) Z) : Measure ℝ) z‖ ≤
      2 * (1 - cdf (A.spectralMeasure hA.isHermitian : Measure ℝ) M) / z.im := by
  let B₁ := Matrix.anisotropicSampleCovariance A Z
  let B₂ := Matrix.anisotropicSampleCovariance (truncPSD M A) Z
  have hB₁_h := Matrix.isHermitian_anisotropicSampleCovariance A Z
  have hB₂_h := Matrix.isHermitian_anisotropicSampleCovariance (truncPSD M A) Z
  rw [← spectralMeasure_map_ofReal_psd hB₁_h, ← spectralMeasure_map_ofReal_psd hB₂_h]
  have hrank := Matrix.IsHermitian.norm_resolventTransform_spectralMeasure_sub_le_rank
    (isHermitian_map_ofReal hB₁_h) (isHermitian_map_ofReal hB₂_h) hz.ne'
  simp only [Fintype.card_fin, abs_of_pos hz] at hrank
  have hmap_rank : (B₁.map Complex.ofReal - B₂.map Complex.ofReal).rank = (B₁ - B₂).rank := by
    have hsub : B₁.map Complex.ofReal - B₂.map Complex.ofReal =
        (B₁ - B₂).map Complex.ofRealHom := by
      ext i j; simp
    rw [hsub]
    exact Matrix.rank_map (B₁ - B₂) Complex.ofRealHom
  rw [hmap_rank] at hrank
  let S := CFC.sqrt A
  let SM := CFC.sqrt (truncPSD M A)
  let SZ := Matrix.sampleCovariance Z
  have hfac : B₁ - B₂ = (S - SM) * (SZ * S) + (SM * SZ) * (S - SM) := by
    dsimp only [B₁, B₂, S, SM, SZ]
    rw [Matrix.anisotropicSampleCovariance_def, Matrix.anisotropicSampleCovariance_def]
    noncomm_ring
  have hr_B : (B₁ - B₂).rank ≤ 2 * (S - SM).rank := by
    rw [hfac, two_mul]
    exact (Matrix.rank_add_le _ _).trans
      (Nat.add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _))
  have hS_diff : S - SM =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i) -
          Real.sqrt (truncFun M (hA.isHermitian.eigenvalues i))) := by
    dsimp only [S, SM]
    rw [cfc_sqrt_eq_conj hA, cfc_sqrt_truncPSD_eq_conj hA hM, ← map_sub, ← Matrix.diagonal_sub]
    rfl
  have hr_S : (S - SM).rank ≤
      (Finset.univ.filter fun i : Fin p ↦ M < hA.isHermitian.eigenvalues i).card := by
    rw [hS_diff]
    refine (rank_conjStarAlgAut_le _ _).trans ((rank_diagonal_le_card_ne_zero _).trans ?_)
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hle
    push Not at hle
    exact hi (sub_eq_zero.mpr (congrArg Real.sqrt
      (truncFun_eq_self (hA.eigenvalues_nonneg i) hle).symm))
  have hr_real : ((B₁ - B₂).rank : ℝ) ≤
      2 * ((Finset.univ.filter fun i : Fin p ↦ M < hA.isHermitian.eigenvalues i).card : ℝ) := by
    exact_mod_cast hr_B.trans (Nat.mul_le_mul_left 2 hr_S)
  refine hrank.trans ?_
  rw [← card_gt_eigenvalues_div_eq hA.isHermitian M]
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    Nat.cast_pos.mpr (by rw [← Fintype.card_fin p]; exact Fintype.card_pos)
  calc
    ((B₁ - B₂).rank : ℝ) / ((p : ℝ) * z.im)
      ≤ (2 * ((Finset.univ.filter fun i : Fin p ↦ M < hA.isHermitian.eigenvalues i).card : ℝ)) /
          ((p : ℝ) * z.im) := div_le_div_of_nonneg_right hr_real (by positivity)
    _ = 2 * (((Finset.univ.filter fun i : Fin p ↦ M < hA.isHermitian.eigenvalues i).card : ℝ) /
          (p : ℝ)) / z.im := by ring

end SpectralTruncation

/-! ### Section 3: Kernel Lipschitz bounds and main LSD proof -/

section MainProof

private lemma silversteinKern_bounds {w z : ℂ} {M c₀ : ℝ}
    (hz : 0 < z.im) (hM : 0 ≤ M) (hc₀ : 0 < c₀)
    (hw_im : c₀ / 2 ≤ w.im) (hs_im : z.im ≤ (-w⁻¹).im) :
    let g : ℝ → ℂ := fun t ↦ (t : ℂ) / (1 + (t : ℂ) * w)
    ContinuousOn g (Icc 0 M) ∧
      (∀ t ∈ Icc 0 M, ‖g t‖ ≤ M * (2 / c₀) / z.im) ∧
      (∀ x ∈ Icc 0 M, ∀ y ∈ Icc 0 M,
        ‖g x - g y‖ ≤ ((2 / c₀) ^ 2 / z.im ^ 2) * |x - y|) := by
  intro g
  have hw_pos : 0 < w.im := (half_pos hc₀).trans_le hw_im
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hw_pos; exact lt_irrefl _ hw_pos
  set s : ℂ := -w⁻¹
  have hs_ne (t : ℝ) : s - (t : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
    linarith
  have hs_norm_ge (t : ℝ) : z.im ≤ ‖s - (t : ℂ)‖ := by
    have him : (s - (t : ℂ)).im = s.im := by simp
    calc
      z.im ≤ s.im := hs_im
      _ = (s - (t : ℂ)).im := him.symm
      _ ≤ |(s - (t : ℂ)).im| := le_abs_self _
      _ ≤ ‖s - (t : ℂ)‖ := Complex.abs_im_le_norm _
  have hs_norm_le : ‖s‖ ≤ 2 / c₀ := by
    have hw_ge : c₀ / 2 ≤ ‖w‖ := hw_im.trans ((le_abs_self _).trans (Complex.abs_im_le_norm w))
    rw [show s = -w⁻¹ from rfl, norm_neg, norm_inv]
    exact (inv_anti₀ (half_pos hc₀) hw_ge).trans_eq (by field_simp [hc₀.ne'])
  have hg_eq (t : ℝ) : g t = (t : ℂ) * s / (s - (t : ℂ)) := by
    have hs0 : s ≠ 0 := by
      dsimp only [s]
      exact neg_ne_zero.mpr (inv_ne_zero hw_ne)
    have h1 : s - (t : ℂ) = s * (1 + (t : ℂ) * w) := by
      dsimp only [s]; field_simp [hw_ne]; ring
    dsimp only [g]
    rw [h1, mul_comm (t : ℂ) s, mul_div_mul_left _ _ hs0]
  refine ⟨?_, ?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) * s / (s - (t : ℂ))) :=
      (Complex.continuous_ofReal.mul continuous_const).div
        (continuous_const.sub Complex.continuous_ofReal) hs_ne
    exact (funext hg_eq ▸ hcont).continuousOn
  · intro t ht
    rw [hg_eq t, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact div_le_div₀ (by positivity)
      (mul_le_mul ht.2 hs_norm_le (norm_nonneg _) hM) hz (hs_norm_ge t)
  · intro x _ y _
    have hsub : g x - g y = s ^ 2 * ((x : ℂ) - (y : ℂ)) / ((s - (x : ℂ)) * (s - (y : ℂ))) := by
      rw [hg_eq x, hg_eq y]
      field_simp [hs_ne x, hs_ne y]
      ring
    rw [hsub, norm_div, norm_mul, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hden_ge : z.im ^ 2 ≤ ‖s - (x : ℂ)‖ * ‖s - (y : ℂ)‖ := by
      rw [sq]
      exact mul_le_mul (hs_norm_ge x) (hs_norm_ge y) hz.le (norm_nonneg _)
    have hnum_le : ‖s‖ ^ 2 * |x - y| ≤ (2 / c₀) ^ 2 * |x - y| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs_norm_le 2) (abs_nonneg _)
    calc
      ‖s‖ ^ 2 * |x - y| / (‖s - (x : ℂ)‖ * ‖s - (y : ℂ)‖)
        ≤ (2 / c₀) ^ 2 * |x - y| / z.im ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hz) hden_ge
      _ = (2 / c₀) ^ 2 / z.im ^ 2 * |x - y| := by ring

private lemma tendsto_silverstein_residual_bound
    {p n : ℕ → ℕ} {c M M₄ : ℝ} (hSched : IsMarchenkoPasturSchedule p n c)
    {z : ℂ} (hz : 0 < z.im) :
    let r : ℕ → ℝ := fun k ↦ (p k : ℝ) / (n k : ℝ)
    let c₀ : ℕ → ℝ := fun k ↦ z.im / ((2 * r k * M + 1 + |z.re|) ^ 2 + z.im ^ 2)
    let Eβ : ℕ → ℝ := fun k ↦
      (‖z‖ / z.im) ^ 4 * (3 * M ^ 2 * (2 * M₄ * r k + 3) / ((n k : ℝ) * z.im ^ 2))
    let Δ : ℕ → ℝ := fun k ↦
      2 * Real.sqrt (Eβ k) * (Real.sqrt (4 * M₄ + 2) * M / z.im ^ 2) +
        (‖z‖ / z.im) * (Real.sqrt (2 * M₄) * M / (Real.sqrt (p k : ℝ) * z.im ^ 2)) +
        (‖z‖ / z.im) * (M / ((p k : ℝ) * z.im ^ 2))
    Tendsto (fun k ↦ r k * ‖z‖ * (2 / c₀ k) * Δ k) atTop (𝓝 0) := by
  intro r c₀ Eβ Δ
  have hr : Tendsto r atTop (𝓝 c) := hSched.tendsto_aspectRatio
  have hn_top : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hSched.tendsto_sampleSize_atTop
  have hp_top : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hSched.tendsto_featureDim_atTop
  have hsqrt_p_top : Tendsto (fun k ↦ Real.sqrt (p k : ℝ)) atTop atTop :=
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
      (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le
        (Real.sqrt_le_sqrt hx))⟩).comp hp_top
  have hc₀_lim : Tendsto c₀ atTop
      (𝓝 (z.im / ((2 * c * M + 1 + |z.re|) ^ 2 + z.im ^ 2))) := by
    refine tendsto_const_nhds.div ?_ (by positivity)
    exact (((((tendsto_const_nhds.mul hr).mul tendsto_const_nhds).add
      tendsto_const_nhds).add tendsto_const_nhds).pow 2).add tendsto_const_nhds
  have hc₀_pos : 0 < z.im / ((2 * c * M + 1 + |z.re|) ^ 2 + z.im ^ 2) :=
    div_pos hz (by positivity)
  have hEβ_zero : Tendsto Eβ atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦ 3 * M ^ 2 * (2 * M₄ * r k + 3)) atTop
        (𝓝 (3 * M ^ 2 * (2 * M₄ * c + 3))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul hr).add tendsto_const_nhds)
    have hden : Tendsto (fun k ↦ (n k : ℝ) * z.im ^ 2) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hz) hn_top
    simpa [Eβ] using tendsto_const_nhds.mul (hnum.div_atTop hden)
  have hΔ1 : Tendsto (fun k ↦ 2 * Real.sqrt (Eβ k) * (Real.sqrt (4 * M₄ + 2) * M / z.im ^ 2))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto 0 |>.comp hEβ_zero)).mul
      tendsto_const_nhds
  have hΔ2 : Tendsto (fun k ↦
      (‖z‖ / z.im) * (Real.sqrt (2 * M₄) * M / (Real.sqrt (p k : ℝ) * z.im ^ 2))) atTop (𝓝 0) := by
    have hden : Tendsto (fun k ↦ Real.sqrt (p k : ℝ) * z.im ^ 2) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hz) hsqrt_p_top
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hden)
  have hΔ3 : Tendsto (fun k ↦ (‖z‖ / z.im) * (M / ((p k : ℝ) * z.im ^ 2))) atTop (𝓝 0) := by
    have hden : Tendsto (fun k ↦ (p k : ℝ) * z.im ^ 2) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hz) hp_top
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hden)
  have hΔ_zero : Tendsto Δ atTop (𝓝 0) := by
    simpa [Δ] using (hΔ1.add hΔ2).add hΔ3
  have hpref : Tendsto (fun k ↦ r k * ‖z‖ * (2 / c₀ k)) atTop
      (𝓝 (c * ‖z‖ * (2 / (z.im / ((2 * c * M + 1 + |z.re|) ^ 2 + z.im ^ 2))))) :=
    (hr.mul tendsto_const_nhds).mul (tendsto_const_nhds.div hc₀_lim hc₀_pos.ne')
  simpa using hpref.mul hΔ_zero

/-- Complete proof under standard Lean axioms of limiting spectral distribution convergence in
probability for
independent random PSD product sample covariance ensembles. -/
theorem independentPSDProduct_hasLimitingSpectralDistributionInProb_proof
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    {c M₄ : ℝ} {H : Measure ℝ}
    (hSched : IsMarchenkoPasturSchedule p n c)
    (hH : IsCompactNonnegProbMeasure H)
    (hM₄ : 0 < M₄)
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hT_meas : ∀ k, AEMeasurable (T k) P)
    (hIndep : ∀ k, IndepFun (T k) (Z k) P)
    (hT_psd : ∀ k ω, (T k ω).PosSemidef)
    (hT_lsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT_psd k ω).isHermitian) H) :
    HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω))
      (generalizedMarchenkoPasturMeasure c H) := by
  have : IsProbabilityMeasure H := hH.isProbabilityMeasure
  have : IsProbabilityMeasure (generalizedMarchenkoPasturMeasure c H) :=
    (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
      hSched.aspectRatio_pos hH).isProbabilityMeasure
  have hMeas_B (k : ℕ) (i j : Fin (p k)) :
      AEStronglyMeasurable (fun ω ↦ Matrix.anisotropicSampleCovariance (T k ω) (Z k ω) i j) P := by
    have heq : (fun ω ↦ Matrix.anisotropicSampleCovariance (T k ω) (Z k ω) i j) =
        fun ω ↦ cfcAnisotropic (T k ω) (Z k ω) i j :=
      funext fun ω ↦
        congrFun (congrFun (cfcAnisotropic_eq_of_posSemidef (hT_psd k ω) (Z k ω)).symm i) j
    rw [heq]
    have heval : Measurable (fun M : Matrix (Fin (p k)) (Fin (p k)) ℝ ↦ M i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact ((heval.comp measurable_cfcAnisotropic).comp_aemeasurable
      ((hT_meas k).prodMk (hZ k).aemeasurable)).aestronglyMeasurable
  have hT_cdf : ∀ x : ℝ, H {x} = 0 →
      TendstoInMeasure P
        (fun k ω ↦ cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) x)
        atTop (fun _ ↦ cdf H x) :=
    ((hasLimitingSpectralDistributionInProb_iff P _ H).mp hT_lsd).2
  refine hasLimitingSpectralDistributionInProb_of_tendstoInMeasure_resolventTransform
    (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)) hMeas_B fun z hz ↦ ?_
  have hc_pos : 0 < c := hSched.aspectRatio_pos
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hz; exact lt_irrefl _ hz
  let M : ℝ := upperSupportEdge H + 1
  have hM_pos : 0 < M := by linarith [hH.upperSupportEdge_nonneg]
  have hM_nn : 0 ≤ M := hM_pos.le
  have hH_Icc : ∀ᵐ t ∂H, t ∈ Icc 0 M :=
    hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ⟨ht.1, ht.2.trans (by dsimp only [M]; linarith)⟩
  have hH_M0 : H {M} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hH.ae_mem_Icc_upperSupportEdge)
    rw [Set.mem_singleton_iff.mp hx]
    intro hmem
    dsimp only [M] at hmem
    linarith [hmem.2]
  have hH_cdf_M : cdf H M = 1 := by
    rw [cdf_eq_real]
    have hcompl0 : H (Iic M)ᶜ = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hH.ae_mem_Icc_upperSupportEdge)
      intro hmem
      exact hx (hmem.2.trans (by dsimp only [M]; linarith))
    have h1 := probReal_compl_eq_one_sub (μ := H) (s := Iic M) measurableSet_Iic
    rw [Measure.real, hcompl0, ENNReal.toReal_zero] at h1
    linarith
  let TM : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun k ω ↦ truncPSD M (T k ω)
  have hTM_psd (k : ℕ) (ω : Ω) : (TM k ω).PosSemidef := posSemidef_truncPSD (hT_psd k ω) hM_nn
  have hTM_op (k : ℕ) (ω : Ω) : open scoped Matrix.Norms.L2Operator in ‖TM k ω‖ ≤ M :=
    l2_opNorm_truncPSD_le (hT_psd k ω) hM_nn
  let mEmp : ℕ → Ω → ℂ := fun k ω ↦
    resolventTransform
      ((Matrix.anisotropicSampleCovariance (T k ω) (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)) : Measure ℝ) z
  let mEmpM : ℕ → Ω → ℂ := fun k ω ↦
    resolventTransform
      ((Matrix.anisotropicSampleCovariance (TM k ω) (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (TM k ω) (Z k ω)) : Measure ℝ) z
  let mtildeM : ℕ → Ω → ℂ := fun k ω ↦
    ((p k : ℂ) / (n k : ℂ)) * mEmpM k ω + (((p k : ℂ) / (n k : ℂ)) - 1) / z
  set mStar : ℂ := generalizedCompanionMPStieltjes c H z
  set mLim : ℂ := resolventTransform (generalizedMarchenkoPasturMeasure c H) z
  -- Step A: companion Stieltjes transform of truncated ensemble converges in measure to mStar
  have hStepA : TendstoInMeasure P mtildeM atTop (fun _ ↦ mStar) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    obtain ⟨κ, hκ_pos, hstab⟩ := exists_silverstein_stability_const hc_pos.le hH hz
    let r_hi : ℝ := c + 1
    let c₀_lo : ℝ := z.im / ((2 * r_hi * M + 1 + |z.re|) ^ 2 + z.im ^ 2)
    have hc₀_lo_pos : 0 < c₀_lo := div_pos hz (by positivity)
    let K_g : ℝ := M * (2 / c₀_lo) / z.im
    let L_g : ℝ := (2 / c₀_lo) ^ 2 / z.im ^ 2
    have hKg_nn : 0 ≤ K_g := by positivity
    have hLg_nn : 0 ≤ L_g := by positivity
    let η : ℝ := min (z.im / 2) (ε / (2 * κ))
    have hη_pos : 0 < η := lt_min (half_pos hz) (div_pos hε (by positivity))
    have hη_lt_im : η < z.im := (min_le_left _ _).trans_lt (half_lt_self hz)
    have hκη : κ * η ≤ ε / 2 := by
      have h1 : η ≤ ε / (2 * κ) := min_le_right _ _
      calc
        κ * η ≤ κ * (ε / (2 * κ)) := mul_le_mul_of_nonneg_left h1 hκ_pos.le
        _ = ε / 2 := by field_simp [hκ_pos.ne']
    let δ : ℝ := η / (12 * c * L_g + 1)
    have hδ_pos : 0 < δ := div_pos hη_pos (by positivity)
    obtain ⟨N, t, ht0, htN, ht_mono, ht_mesh, ht_cont⟩ :=
      exists_continuity_grid (H := H) hM_nn hδ_pos
    let ρ : ℝ := η / (12 * c * K_g + 1)
    have hρ_pos : 0 < ρ := div_pos hη_pos (by positivity)
    have hc_Lg_δ : c * (2 * L_g * δ) ≤ η / 6 := by
      have hden_pos : 0 < 12 * c * L_g + 1 := by positivity
      dsimp only [δ]
      rw [show c * (2 * L_g * (η / (12 * c * L_g + 1))) =
        (2 * c * L_g * η) / (12 * c * L_g + 1) by ring, div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith [mul_nonneg (mul_nonneg hc_pos.le hLg_nn) hη_pos.le]
    have hc_Kg_ρ : c * (2 * K_g * ρ) ≤ η / 6 := by
      have hden_pos : 0 < 12 * c * K_g + 1 := by positivity
      dsimp only [ρ]
      rw [show c * (2 * K_g * (η / (12 * c * K_g + 1))) =
        (2 * c * K_g * η) / (12 * c * K_g + 1) by ring, div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith [mul_nonneg (mul_nonneg hc_pos.le hKg_nn) hη_pos.le]
    -- Eventual bounds on the deterministic sequence constants
    have hev_r_hi : ∀ᶠ k in atTop, (p k : ℝ) / (n k : ℝ) ≤ r_hi :=
      hSched.tendsto_aspectRatio.eventually (Iic_mem_nhds (by dsimp only [r_hi]; linarith))
    have hev_res : ∀ᶠ k in atTop,
        let r := (p k : ℝ) / (n k : ℝ)
        let c₀ := z.im / ((2 * r * M + 1 + |z.re|) ^ 2 + z.im ^ 2)
        let Eβ := (‖z‖ / z.im) ^ 4 * (3 * M ^ 2 * (2 * M₄ * r + 3) / ((n k : ℝ) * z.im ^ 2))
        let Δ :=
          2 * Real.sqrt Eβ * (Real.sqrt (4 * M₄ + 2) * M / z.im ^ 2) +
            (‖z‖ / z.im) * (Real.sqrt (2 * M₄) * M / (Real.sqrt (p k : ℝ) * z.im ^ 2)) +
            (‖z‖ / z.im) * (M / ((p k : ℝ) * z.im ^ 2))
        r * ‖z‖ * (2 / c₀) * Δ ≤ η / 3 :=
      (tendsto_silverstein_residual_bound (M := M) (M₄ := M₄) hSched hz).eventually
        (Iic_mem_nhds (by positivity))
    have hev_rc : ∀ᶠ k in atTop, |(p k : ℝ) / (n k : ℝ) - c| * K_g ≤ η / 3 := by
      have h0 : Tendsto (fun k ↦ |(p k : ℝ) / (n k : ℝ) - c| * K_g) atTop (𝓝 0) := by
        simpa using
          ((hSched.tendsto_aspectRatio.sub (tendsto_const_nhds (x := c))).abs).mul
            (tendsto_const_nhds (x := K_g))
      exact h0.eventually (Iic_mem_nhds (by positivity))
    -- Grid-bad event E_grid k and proof that P (E_grid k) → 0
    let E_grid (k : ℕ) : Set Ω :=
      {ω | ρ < ∑ j : Fin (N + 1),
        |cdf ((TM k ω).spectralMeasure (hTM_psd k ω).isHermitian : Measure ℝ) (t j) -
          cdf H (t j)|}
    have hE_grid_zero : Tendsto (fun k ↦ P (E_grid k)) atTop (𝓝 0) := by
      let ρ' : ℝ := ρ / (2 * ((N + 1 : ℕ) : ℝ))
      have hρ'_pos : 0 < ρ' := div_pos hρ_pos (by positivity)
      have hsub (k : ℕ) : E_grid k ⊆
          {ω | ρ' ≤ |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M -
              cdf H M|} ∪
          ⋃ j : Fin (N + 1),
            {ω | ρ' ≤ |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) (t j) -
              cdf H (t j)|} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
          not_le] at hnot
        have hM_lt : 1 - cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M <
            ρ' := by
          have hle1 : cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M ≤ 1 := by
            rw [cdf_eq_real, Measure.real]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
          have habs : |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M -
              cdf H M| =
              1 - cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M := by
            rw [hH_cdf_M, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
          rw [← habs]
          exact hnot.1
        have hsum_lt : ∑ j : Fin (N + 1),
            |cdf ((TM k ω).spectralMeasure (hTM_psd k ω).isHermitian : Measure ℝ) (t j) -
              cdf H (t j)| < ∑ _j : Fin (N + 1), (2 * ρ') := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
          have htri : |cdf ((TM k ω).spectralMeasure (hTM_psd k ω).isHermitian : Measure ℝ) (t j) -
              cdf H (t j)| ≤
              |cdf ((TM k ω).spectralMeasure (hTM_psd k ω).isHermitian : Measure ℝ) (t j) -
                cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) (t j)| +
              |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) (t j) -
                cdf H (t j)| := abs_sub_le _ _ _
          have htrunc := abs_cdf_truncPSD_sub_le (hT_psd k ω) hM_nn (t j)
          linarith [hnot.2 j]
        have hsum_eq : ∑ _j : Fin (N + 1), (2 * ρ') = ρ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ρ']
          field_simp [show ((N + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        exact (not_lt_of_ge (hsum_lt.le.trans_eq hsum_eq)) hω
      have hM_tend : Tendsto (fun k ↦ P {ω | ρ' ≤
          |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M - cdf H M|})
          atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp (hT_cdf M hH_M0)) ρ' hρ'_pos
      have hj_tend (j : Fin (N + 1)) : Tendsto (fun k ↦ P {ω | ρ' ≤
          |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) (t j) - cdf H (t j)|})
          atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs] using
          (tendstoInMeasure_iff_norm.mp (hT_cdf (t j) (ht_cont j))) ρ' hρ'_pos
      have hrhs_tend : Tendsto (fun k ↦
          P {ω | ρ' ≤ |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M -
              cdf H M|} +
          ∑ j : Fin (N + 1), P {ω | ρ' ≤
              |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) (t j) -
                cdf H (t j)|}) atTop (𝓝 0) := by
        have hsum0 : ∀ s : Finset (Fin (N + 1)),
            Tendsto (fun k ↦ ∑ j ∈ s, P {ω | ρ' ≤
              |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) (t j) -
                cdf H (t j)|}) atTop (𝓝 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            simpa using (hj_tend a).add ih
        simpa using hM_tend.add (hsum0 Finset.univ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
        (fun _ ↦ zero_le) fun k ↦ ?_
      exact (measure_mono (hsub k)).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_iUnion_fintype_le P _)))
    have htail_zero : Tendsto (fun k ↦ ENNReal.ofReal (8 / (ε ^ 2 * z.im ^ 2 * (n k : ℝ))))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun k ↦ ε ^ 2 * z.im ^ 2 * (n k : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity)
          (tendsto_natCast_atTop_atTop.comp hSched.tendsto_sampleSize_atTop)
      simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop hden)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hE_grid_zero.add htail_zero)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hev_r_hi, hev_res, hev_rc] with k hk_r_hi hk_res hk_rc
    have : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hSched.sampleSize_pos k)
    let B_bad : Set (Matrix (Fin (p k)) (Fin (p k)) ℝ × Matrix (Fin (p k)) (Fin (n k)) ℝ) :=
      {q | ε ≤ ‖cfcCompanion z q - mStar‖}
    have hB_bad : MeasurableSet B_bad :=
      measurableSet_le measurable_const ((measurable_cfcCompanion z).sub measurable_const).norm
    have hpre_eq : {ω | ε ≤ ‖mtildeM k ω - mStar‖} = (fun ω ↦ (TM k ω, Z k ω)) ⁻¹' B_bad := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B_bad, mtildeM, mEmpM,
        cfcCompanion_eq_of_posSemidef (hTM_psd k ω) (Z k ω) hz.ne']
    have hTM_aem : AEMeasurable (TM k) P := (measurable_truncPSD M).comp_aemeasurable (hT_meas k)
    have hIndep_M : IndepFun (TM k) (Z k) P :=
      (hIndep k).comp (measurable_truncPSD M) measurable_id
    have htonelli : P {ω | ε ≤ ‖mtildeM k ω - mStar‖} =
        ∫⁻ ω, (P.map (Z k)) (Prod.mk (TM k ω) ⁻¹' B_bad) ∂P := by
      rw [hpre_eq, ← Measure.map_apply_of_aemeasurable (hTM_aem.prodMk (hZ k).aemeasurable) hB_bad,
        hIndep_M.map_prod_eq_prod_map_map hTM_aem (hZ k).aemeasurable, Measure.prod_apply hB_bad]
      exact lintegral_map' (measurable_measure_prodMk_left hB_bad).aemeasurable hTM_aem
    let EM : Set Ω := toMeasurable P (E_grid k)
    have hEM_meas : MeasurableSet EM := measurableSet_toMeasurable P (E_grid k)
    have hpt_le (ω : Ω) : (P.map (Z k)) (Prod.mk (TM k ω) ⁻¹' B_bad) ≤
        EM.indicator 1 ω +
          ENNReal.ofReal (8 / (ε ^ 2 * z.im ^ 2 * (n k : ℝ))) := by
      by_cases hω : ω ∈ EM
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have hprob : (P.map (Z k)) (Prod.mk (TM k ω) ⁻¹' B_bad) ≤ 1 := by
          calc
            (P.map (Z k)) (Prod.mk (TM k ω) ⁻¹' B_bad)
              ≤ (P.map (Z k)) Set.univ := measure_mono (Set.subset_univ _)
            _ = P (Z k ⁻¹' Set.univ) :=
                Measure.map_apply_of_aemeasurable (hZ k).aemeasurable MeasurableSet.univ
            _ = 1 := by rw [Set.preimage_univ, measure_univ]
        exact hprob.trans le_self_add
      · rw [Set.indicator_of_notMem hω, zero_add]
        have hnot_grid : ω ∉ E_grid k := fun hmem ↦ hω (subset_toMeasurable P (E_grid k) hmem)
        simp only [E_grid, Set.mem_ofPred_eq, not_lt] at hnot_grid
        let A := TM k ω
        have hA_psd : A.PosSemidef := hTM_psd k ω
        have hA_op : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M := hTM_op k ω
        have hslice : (P.map (Z k)) (Prod.mk A ⁻¹' B_bad) =
            P {ω' | ε ≤ ‖((p k : ℂ) / (n k : ℂ)) *
              resolventTransform
                ((Matrix.anisotropicSampleCovariance A (Z k ω')).spectralMeasure
                  (Matrix.isHermitian_anisotropicSampleCovariance A (Z k ω')) : Measure ℝ) z +
              (((p k : ℂ) / (n k : ℂ)) - 1) / z - mStar‖} := by
          rw [Measure.map_apply_of_aemeasurable (hZ k).aemeasurable
            (hB_bad.preimage measurable_prodMk_left)]
          congr 1
          ext ω'
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, B_bad,
            cfcCompanion_eq_of_posSemidef hA_psd (Z k ω') hz.ne']
        rw [hslice]
        let mtA : Ω → ℂ := fun ω' ↦
          ((p k : ℂ) / (n k : ℂ)) *
            resolventTransform
              ((Matrix.anisotropicSampleCovariance A (Z k ω')).spectralMeasure
                (Matrix.isHermitian_anisotropicSampleCovariance A (Z k ω')) : Measure ℝ) z +
            (((p k : ℂ) / (n k : ℂ)) - 1) / z
        let w : ℂ := ∫ ω', mtA ω' ∂P
        have hspec_w := mean_companion_spec hA_psd hM_nn hA_op (hZ k) hz
        have hw_im_pos : 0 < w.im := hspec_w.1
        have hw_neg_inv : z.im ≤ (-w⁻¹).im := hspec_w.2.2.1
        have hc₀_le : c₀_lo ≤
            z.im / ((2 * ((p k : ℝ) / (n k : ℝ)) * M + 1 + |z.re|) ^ 2 + z.im ^ 2) := by
          refine div_le_div_of_nonneg_left hz.le (by positivity) ?_
          have h1 : 2 * ((p k : ℝ) / (n k : ℝ)) * M + 1 + |z.re| ≤
              2 * r_hi * M + 1 + |z.re| := by nlinarith
          have h2 : 0 ≤ 2 * ((p k : ℝ) / (n k : ℝ)) * M + 1 + |z.re| := by positivity
          nlinarith
        have hw_im_lo : c₀_lo / 2 ≤ w.im :=
          (div_le_div_of_nonneg_right hc₀_le zero_le_two).trans hspec_w.2.2.2.1
        have hkern := silversteinKern_bounds hz hM_nn hc₀_lo_pos hw_im_lo hw_neg_inv
        let g : ℝ → ℂ := fun x ↦ (x : ℂ) / (1 + (x : ℂ) * w)
        let LA : Measure ℝ := (A.spectralMeasure hA_psd.isHermitian : Measure ℝ)
        have hLA_Icc : ∀ᵐ x ∂LA, x ∈ Icc 0 M :=
          ae_mem_Icc_spectralMeasure_of_posSemidef_of_l2_opNorm_le hA_psd hA_op
        have hres1 : ‖(z - ((p k : ℂ) / (n k : ℂ)) * ∫ x : ℝ, g x ∂LA) - (-w⁻¹)‖ ≤ η / 3 :=
          (norm_silverstein_residual_fixedPop_le hA_psd hM_nn hA_op hM₄ (hZ k) hz).trans hk_res
        have hIntLA_bd : ‖∫ x : ℝ, g x ∂LA‖ ≤ K_g := by
          refine (norm_integral_le_of_norm_le_const (hLA_Icc.mono hkern.2.1)).trans_eq ?_
          rw [probReal_univ, mul_one]
        have hres2 : ‖(((p k : ℂ) / (n k : ℂ)) - (c : ℂ)) * ∫ x : ℝ, g x ∂LA‖ ≤ η / 3 := by
          rw [norm_mul, show ((p k : ℂ) / (n k : ℂ)) - (c : ℂ) =
            (((p k : ℝ) / (n k : ℝ) - c : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left hIntLA_bd (abs_nonneg _)).trans hk_rc
        have hres3 : ‖(c : ℂ) * (∫ x : ℝ, g x ∂LA - ∫ x : ℝ, g x ∂H)‖ ≤ η / 3 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
          have hgrid := norm_integral_sub_integral_le_of_grid hM_nn hLg_nn hKg_nn hLA_Icc hH_Icc
            hkern.1 hkern.2.2 hkern.2.1 t ht0 htN ht_mono ht_mesh
          have hgrid2 : ‖∫ x : ℝ, g x ∂LA - ∫ x : ℝ, g x ∂H‖ ≤ 2 * L_g * δ + 2 * K_g * ρ :=
            hgrid.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnot_grid (by positivity)))
          calc
            c * ‖∫ x : ℝ, g x ∂LA - ∫ x : ℝ, g x ∂H‖
              ≤ c * (2 * L_g * δ + 2 * K_g * ρ) := mul_le_mul_of_nonneg_left hgrid2 hc_pos.le
            _ = c * (2 * L_g * δ) + c * (2 * K_g * ρ) := by ring
            _ ≤ η / 6 + η / 6 := add_le_add hc_Lg_δ hc_Kg_ρ
            _ = η / 3 := by ring
        have hres_eq : (z - (c : ℂ) * ∫ x : ℝ, g x ∂H) - (-w⁻¹) =
            ((z - ((p k : ℂ) / (n k : ℂ)) * ∫ x : ℝ, g x ∂LA) - (-w⁻¹)) +
              (((p k : ℂ) / (n k : ℂ)) - (c : ℂ)) * ∫ x : ℝ, g x ∂LA +
              (c : ℂ) * (∫ x : ℝ, g x ∂LA - ∫ x : ℝ, g x ∂H) := by ring
        have hres_tot : ‖(z - (c : ℂ) * ∫ x : ℝ, g x ∂H) - (-w⁻¹)‖ ≤ η := by
          rw [hres_eq]
          refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
          linarith
        have hw_dist : ‖w - mStar‖ ≤ ε / 2 :=
          (hstab w hw_im_pos hw_neg_inv (hres_tot.trans_lt hη_lt_im)).trans
            ((mul_le_mul_of_nonneg_left hres_tot hκ_pos.le).trans hκη)
        have hset_sub : {ω' | ε ≤ ‖mtA ω' - mStar‖} ⊆
            {ω' | (ε / 2) ^ 2 ≤ ‖mtA ω' - w‖ ^ 2} := by
          intro ω' hω'
          change ε ≤ ‖mtA ω' - mStar‖ at hω'
          have hge : ε / 2 ≤ ‖mtA ω' - w‖ := by
            have htri : ‖mtA ω' - mStar‖ ≤ ‖mtA ω' - w‖ + ‖w - mStar‖ := by
              rw [show mtA ω' - mStar = (mtA ω' - w) + (w - mStar) by ring]
              exact norm_add_le _ _
            linarith
          exact pow_le_pow_left₀ (by positivity) hge 2
        have hvar := integral_norm_companion_sub_mean_sq_le A (hZ k) hz
        have hsq_int : Integrable (fun ω' ↦ ‖mtA ω' - w‖ ^ 2) P := by
          have hmem := (memLp_two_bounded_diff_complex (hZ k) (measurable_companion A hz.ne')
            (fun Z0 ↦ norm_companion_le A Z0 hz)).sub (memLp_const w)
          exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all P fun ω' ↦ sq_nonneg ‖mtA ω' - w‖) hsq_int ((ε / 2) ^ 2)
        have hreal_bd : P.real {ω' | (ε / 2) ^ 2 ≤ ‖mtA ω' - w‖ ^ 2} ≤
            8 / (ε ^ 2 * z.im ^ 2 * (n k : ℝ)) := by
          have h1 : (ε / 2) ^ 2 * P.real {ω' | (ε / 2) ^ 2 ≤ ‖mtA ω' - w‖ ^ 2} ≤
              2 / ((n k : ℝ) * z.im ^ 2) := hmarkov.trans hvar
          have hε2_pos : 0 < (ε / 2) ^ 2 := by positivity
          have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hSched.sampleSize_pos k)
          rw [← le_div_iff₀' hε2_pos] at h1
          exact h1.trans_eq (by field_simp [hε.ne', hz.ne', hn_pos.ne']; ring)
        refine (measure_mono hset_sub).trans ?_
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hreal_bd
    rw [htonelli]
    calc
      ∫⁻ ω, (P.map (Z k)) (Prod.mk (TM k ω) ⁻¹' B_bad) ∂P
        ≤ ∫⁻ ω, (EM.indicator 1 ω +
            ENNReal.ofReal (8 / (ε ^ 2 * z.im ^ 2 * (n k : ℝ)))) ∂P := lintegral_mono hpt_le
      _ = (∫⁻ ω, EM.indicator 1 ω ∂P) +
            ∫⁻ _ω, ENNReal.ofReal (8 / (ε ^ 2 * z.im ^ 2 * (n k : ℝ))) ∂P :=
          lintegral_add_right _ measurable_const
      _ = P (E_grid k) + ENNReal.ofReal (8 / (ε ^ 2 * z.im ^ 2 * (n k : ℝ))) := by
          rw [lintegral_indicator_one hEM_meas, measure_toMeasurable, lintegral_const,
            measure_univ, mul_one]
  -- Step B: transfer from companion mtildeM to sample Stieltjes transform mEmpM
  have hStepB : TendstoInMeasure P mEmpM atTop (fun _ ↦ mLim) := by
    have hrel : mStar = (c : ℂ) * mLim + ((c : ℂ) - 1) / z := by
      have h1 := resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc_pos hH hz
      rwa [resolventTransform_generalizedCompanionMPMeasure hc_pos.le hH hz] at h1
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hA_ev := (tendstoInMeasure_iff_norm.mp hStepA) (c * ε / 2) (by positivity)
    have hev_rc : ∀ᶠ k in atTop, |(p k : ℝ) / (n k : ℝ) - c| * (2 / z.im) < c * ε / 2 := by
      have h0 : Tendsto (fun k ↦ |(p k : ℝ) / (n k : ℝ) - c| * (2 / z.im)) atTop (𝓝 0) := by
        simpa using
          ((hSched.tendsto_aspectRatio.sub (tendsto_const_nhds (x := c))).abs).mul
            (tendsto_const_nhds (x := 2 / z.im))
      exact h0.eventually (Iio_mem_nhds (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA_ev
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hev_rc] with k hk_rc
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have halg : (c : ℂ) * (mEmpM k ω - mLim) =
        (mtildeM k ω - mStar) -
          (((p k : ℂ) / (n k : ℂ)) - (c : ℂ)) * (mEmpM k ω + z⁻¹) := by
      dsimp only [mtildeM]
      rw [hrel]
      field_simp [hz0]
      ring
    have hm_bd : ‖mEmpM k ω‖ ≤ z.im⁻¹ := by
      refine (norm_resolventTransform_le hz.ne').trans_eq ?_
      simp [abs_of_pos hz, probReal_univ]
    have hzinv_bd : ‖z⁻¹‖ ≤ z.im⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hz ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have hsum_bd : ‖mEmpM k ω + z⁻¹‖ ≤ 2 / z.im := by
      calc
        ‖mEmpM k ω + z⁻¹‖ ≤ ‖mEmpM k ω‖ + ‖z⁻¹‖ := norm_add_le _ _
        _ ≤ z.im⁻¹ + z.im⁻¹ := add_le_add hm_bd hzinv_bd
        _ = 2 / z.im := by ring
    have hnorm_c : c * ‖mEmpM k ω - mLim‖ ≤
        ‖mtildeM k ω - mStar‖ + |(p k : ℝ) / (n k : ℝ) - c| * (2 / z.im) := by
      have h1 : ‖(c : ℂ) * (mEmpM k ω - mLim)‖ = c * ‖mEmpM k ω - mLim‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      rw [← h1, halg]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, show ((p k : ℂ) / (n k : ℂ)) - (c : ℂ) =
        (((p k : ℝ) / (n k : ℝ) - c : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)
    have hce : c * ε ≤ c * ‖mEmpM k ω - mLim‖ := mul_le_mul_of_nonneg_left hω hc_pos.le
    linarith
  -- Step C: remove spectral truncation of T k via rank perturbation bound
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hB_ev := (tendstoInMeasure_iff_norm.mp hStepB) (ε / 2) (half_pos hε)
  have hM_ev : Tendsto (fun k ↦ P {ω | ε * z.im / 4 ≤
      |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M - cdf H M|})
      atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using
      (tendstoInMeasure_iff_norm.mp (hT_cdf M hH_M0)) (ε * z.im / 4) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hB_ev.add hM_ev) (fun _ ↦ zero_le) fun k ↦ ?_
  have hsub : {ω | ε ≤ ‖mEmp k ω - mLim‖} ⊆
      {ω | ε / 2 ≤ ‖mEmpM k ω - mLim‖} ∪
      {ω | ε * z.im / 4 ≤
        |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M - cdf H M|} := by
    intro ω hω
    change ε ≤ ‖mEmp k ω - mLim‖ at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hle1 : cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M ≤ 1 := by
      rw [cdf_eq_real, Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have habs : 1 - cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M =
        |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M - cdf H M| := by
      rw [hH_cdf_M, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    have hdiff := norm_resolventTransform_anisotropic_sub_truncPSD_le (hT_psd k ω) (Z k ω) hM_nn hz
    have hdiff_lt : ‖mEmp k ω - mEmpM k ω‖ < ε / 2 := by
      calc
        ‖mEmp k ω - mEmpM k ω‖
          ≤ 2 * (1 - cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M) / z.im :=
            hdiff
        _ = 2 * |cdf ((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) M -
              cdf H M| / z.im := by rw [habs]
        _ < 2 * (ε * z.im / 4) / z.im :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnot.2 zero_lt_two) hz
        _ = ε / 2 := by field_simp [hz.ne']; ring
    have htri : ‖mEmp k ω - mLim‖ ≤ ‖mEmp k ω - mEmpM k ω‖ + ‖mEmpM k ω - mLim‖ := by
      rw [show mEmp k ω - mLim = (mEmp k ω - mEmpM k ω) + (mEmpM k ω - mLim) by ring]
      exact norm_add_le _ _
    linarith [hω, hnot.1]
  exact (measure_mono hsub).trans (measure_union_le _ _)

end MainProof

end ProbabilityTheory
