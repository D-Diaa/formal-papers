module

public import PaperLib.Analysis.Noncompactness.Weak
public import PaperLib.Analysis.Spectral.RieszPerturbation
public import TauCeti.Analysis.InnerProductSpace.Sylvester
import TauCeti.Analysis.Fourier.HaagerupZsido.Fourier
import TauCeti.Analysis.Fourier.HaagerupZsido.Mass
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# The Haagerup–Zsidó / Albeverio–Makarov–Motovilov Sylvester Inverse Norm Bound

Quantitative lower bounds for the Sylvester operator `D.sylvester A : X ↦ D ∘L X - X ∘L A` and
explicit `π / (2 δ)` operator-norm upper bounds on its inverse `(D.sylvester A)⁻¹` when `D` and `A`
are bounded self-adjoint operators on complete Hilbert spaces whose spectra are separated by
`δ > 0`.

Following Albeverio–Makarov–Motovilov / Haagerup–Zsidó, for unit separation `δ = 1` we approximate
`D` and `A` in operator norm within `ε > 0` by finite spectral-projection step operators `D_ε` and
`A_ε`, solve the Sylvester equation `D_ε X - X A_ε = C_ε` via the Haagerup–Zsidó kernel
`k(t) = -i r(t)` (`TauCeti.HaagerupZsido.reciprocalKernel`),
`X = ∫_ℝ k(t) • (exp(it D_ε) ∘L C_ε ∘L exp(-it A_ε)) dt`,
and apply `‖k‖_{L¹} = π / 2` to obtain `‖X‖ ≤ (π / 2) ‖D.sylvester A X‖`. General `δ > 0`
follows by rescaling, set-distance versions use `Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A)`,
and real Hilbert spaces transfer via `L²` complexification (`complexifyL2`).

## Main declarations

* `ContinuousLinearMap.disjoint_spectrum_of_sep`,
  `ContinuousLinearMap.pos_infSetDist_spectrum_of_disjoint`: disjointness and positivity of the
  infimal spectral separation on nontrivial complete spaces.
* `ContinuousLinearMap.mul_norm_le_norm_sylvester_of_isSelfAdjoint`:
  `(2 / Real.pi) * δ * ‖X‖ ≤ ‖D.sylvester A X‖` for self-adjoint `D`, `A` with spectra separated
  by `δ > 0`.
* `ContinuousLinearMap.norm_sylvester_inv_le_of_isSelfAdjoint`:
  `‖(D.sylvester A)⁻¹‖ ≤ Real.pi / (2 * δ)`.
* `ContinuousLinearMap.mul_infSetDist_norm_le_norm_sylvester_of_isSelfAdjoint`,
  `ContinuousLinearMap.norm_sylvester_inv_le_infSetDist_of_isSelfAdjoint`: `Metric.infSetDist`
  variants on nontrivial complete complex Hilbert spaces.
* `ContinuousLinearMap.mul_norm_le_norm_sylvester_real_of_isSelfAdjoint`: real Hilbert-space
  transfer via `complexifyL2` and `spectrum_complexifyL2`.
* `ContinuousLinearMap.sylvesterNormBound_finTwo_pos_witness`,
  `ContinuousLinearMap.sylvesterNormBound_finTwo_sharpness_witness`: concrete positive and
  sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology TauCeti
open scoped Real ENNReal InnerProductSpace

namespace ContinuousLinearMap

section Helpers

private lemma boundedBorel_sum_apply {X : Type*} [MeasurableSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → BoundedBorelFunction X) (x : X) :
    (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma clm_comp_sum {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (S : F →L[ℂ] G) (T : ι → E →L[ℂ] F) :
    S ∘L (∑ i ∈ s, T i) = ∑ i ∈ s, S ∘L T i := by
  ext v; simp

private lemma clm_sum_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (S : ι → F →L[ℂ] G) (T : E →L[ℂ] F) :
    (∑ i ∈ s, S i) ∘L T = ∑ i ∈ s, S i ∘L T := by
  ext v; simp

private lemma smul_mem_spectrum_of_mem_spectrum_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →L[ℂ] E} {c : ℂ} (hc : c ≠ 0) {z : ℂ}
    (hz : z ∈ spectrum ℂ (c • T)) : c⁻¹ * z ∈ spectrum ℂ T := by
  intro hunit
  have hcunit : IsUnit (algebraMap ℂ (E →L[ℂ] E) c) :=
    IsUnit.map (algebraMap ℂ (E →L[ℂ] E)) hc.isUnit
  have hprod : algebraMap ℂ (E →L[ℂ] E) c * (algebraMap ℂ (E →L[ℂ] E) (c⁻¹ * z) - T) =
      algebraMap ℂ (E →L[ℂ] E) z - c • T := by
    rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ hc]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hres : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - c • T) := hprod ▸ (hcunit.mul hunit)
  exact hz hres

private lemma isSelfAdjoint_real_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (r : ℝ) : IsSelfAdjoint ((r : ℂ) • T) := by
  rw [isSelfAdjoint_iff, star_smul, hT.star_eq, Complex.star_def, Complex.conj_ofReal]

end Helpers

section SpectralSeparation

/-- Spectral separation by `δ > 0` implies disjointness of the spectra. -/
theorem disjoint_spectrum_of_sep {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : F →L[ℂ] F} {A : E →L[ℂ] E} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ μ ∈ spectrum ℂ D, ∀ ν ∈ spectrum ℂ A, δ ≤ ‖μ - ν‖) :
    Disjoint (spectrum ℂ D) (spectrum ℂ A) :=
  Set.disjoint_left.2 fun μ hμ hν ↦ by
    have h := hsep μ hμ μ hν
    rw [sub_self, norm_zero] at h
    linarith

/-- On nontrivial complete complex Banach spaces, two bounded operators with disjoint spectra have
strictly positive infimal spectral distance `Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A)`. -/
theorem pos_infSetDist_spectrum_of_disjoint {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [Nontrivial F]
    {D : F →L[ℂ] F} {A : E →L[ℂ] E} (hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A)) :
    0 < Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) := by
  obtain ⟨vE, hvE⟩ := exists_ne (0 : E)
  obtain ⟨vF, hvF⟩ := exists_ne (0 : F)
  have hNE : Nontrivial (E →L[ℂ] E) :=
    ⟨⟨1, 0, fun h ↦ hvE (by simpa using DFunLike.congr_fun h vE)⟩⟩
  have hNF : Nontrivial (F →L[ℂ] F) :=
    ⟨⟨1, 0, fun h ↦ hvF (by simpa using DFunLike.congr_fun h vF)⟩⟩
  obtain ⟨r, hrpos, hr⟩ :=
    Metric.exists_pos_forall_lt_edist (spectrum.isCompact D) (spectrum.isClosed A) hdisj
  refine lt_of_lt_of_le (NNReal.coe_pos.mpr hrpos) ?_
  refine (Metric.le_infSetDist_iff (spectrum.nonempty D) (spectrum.nonempty A)).2 fun μ hμ ν hν ↦ ?_
  have hed : (r : ℝ≥0∞) < edist μ ν := hr μ hμ ν hν
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
  by_contra! hlt
  exact hed.not_ge (ENNReal.ofReal_le_ofReal hlt.le)

end SpectralSeparation

section SpectralGridApprox

private structure SpectralStepData {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (ε : ℝ) where
  s : Finset ℤ
  bin : ℤ → Set (spectrum ℂ T)
  bin_measurable : ∀ k, MeasurableSet (bin k)
  pairwiseDisjoint : (s : Set ℤ).PairwiseDisjoint bin
  cover : ∀ z : spectrum ℂ T, ∃ k ∈ s, z ∈ bin k
  sample : ℤ → spectrum ℂ T
  sample_mem : ∀ k ∈ s, sample k ∈ bin k
  width_bound : ∀ k ∈ s, ∀ z ∈ bin k, ‖(z : ℂ) - (sample k : ℂ)‖ ≤ ε

private lemma build_spectralStepData {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (SpectralStepData T hT ε) := by
  classical
  let N : ℕ := Nat.floor (‖T‖ / ε) + 1
  have hN : ‖T‖ < (N : ℝ) * ε := by
    have hlt : ‖T‖ / ε < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hε).1 hlt
  let bin : ℤ → Set (spectrum ℂ T) := fun k ↦
    {z : spectrum ℂ T | (z : ℂ).re ∈ Set.Ico ((k : ℝ) * ε) (((k : ℝ) + 1) * ε)}
  have hbin_meas : ∀ k, MeasurableSet (bin k) := fun k ↦
    (Complex.continuous_re.measurable.comp measurable_subtype_coe) measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint bin) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have h1 : (z : ℂ).re < ((k₁ : ℝ) + 1) * ε := hz₁.2
      have h2 : (k₂ : ℝ) * ε ≤ (z : ℂ).re := hz₂.1
      nlinarith
    · have hk : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have h1 : (z : ℂ).re < ((k₂ : ℝ) + 1) * ε := hz₂.2
      have h2 : (k₁ : ℝ) * ε ≤ (z : ℂ).re := hz₁.1
      nlinarith
  let s : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k ↦ (bin k).Nonempty
  have hcov : ∀ z : spectrum ℂ T, ∃ k ∈ s, z ∈ bin k := fun z ↦ by
    have hz_norm : |(z : ℂ).re| ≤ ‖T‖ :=
      (Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2)
    have hz_lt : -(N : ℝ) < (z : ℂ).re / ε ∧ (z : ℂ).re / ε < (N : ℝ) := by
      have h1 : -(N : ℝ) * ε < (z : ℂ).re := by linarith [neg_le_of_abs_le hz_norm]
      have h2 : (z : ℂ).re < (N : ℝ) * ε := by linarith [le_of_abs_le hz_norm]
      exact ⟨(lt_div_iff₀ hε).2 (by linarith), (div_lt_iff₀ hε).2 h2⟩
    let k : ℤ := Int.floor ((z : ℂ).re / ε)
    have hk_floor : (k : ℝ) ≤ (z : ℂ).re / ε ∧ (z : ℂ).re / ε < (k : ℝ) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hz_bin : z ∈ bin k := by
      refine ⟨?_, ?_⟩
      · exact (le_div_iff₀ hε).1 hk_floor.1
      · exact (div_lt_iff₀ hε).1 hk_floor.2
    have hk_lo : -(N : ℤ) ≤ k := Int.le_floor.mpr (by exact_mod_cast hz_lt.1.le)
    have hk_hi : k ≤ (N : ℤ) := by
      have hlt : k < (N : ℤ) + 1 := Int.floor_lt.mpr (by
        have : (z : ℂ).re / ε < (N : ℝ) + 1 := by linarith [hz_lt.2]
        exact_mod_cast this)
      exact Int.lt_add_one_iff.mp hlt
    refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk_lo, hk_hi⟩, ⟨z, hz_bin⟩⟩, hz_bin⟩
  have hne_spec : Nonempty (spectrum ℂ T) := by
    have ⟨v, hv⟩ := exists_ne (0 : H)
    have : Nontrivial (H →L[ℂ] H) :=
      ⟨⟨1, 0, fun h ↦ hv (by simpa using DFunLike.congr_fun h v)⟩⟩
    exact (spectrum.nonempty T).coe_sort
  let z₀ : spectrum ℂ T := Classical.arbitrary (spectrum ℂ T)
  let sample : ℤ → spectrum ℂ T := fun k ↦
    if hk : (bin k).Nonempty then hk.choose else z₀
  have hsample_mem : ∀ k ∈ s, sample k ∈ bin k := fun k hk ↦ by
    have hne : (bin k).Nonempty := (Finset.mem_filter.1 hk).2
    simp only [sample, dite_eq_left hne]
    exact hne.choose_spec
  have hwidth : ∀ k ∈ s, ∀ z ∈ bin k, ‖(z : ℂ) - (sample k : ℂ)‖ ≤ ε := fun k hk z hz ↦ by
    have hs_mem := hsample_mem k hk
    have hre_z : (z : ℂ) = ((z : ℂ).re : ℂ) := hT.mem_spectrum_eq_re z.2
    have hre_s : (sample k : ℂ) = ((sample k : ℂ).re : ℂ) := hT.mem_spectrum_eq_re (sample k).2
    rw [hre_z, hre_s, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hz_ico : (k : ℝ) * ε ≤ (z : ℂ).re ∧ (z : ℂ).re < ((k : ℝ) + 1) * ε := hz
    have hs_ico : (k : ℝ) * ε ≤ (sample k : ℂ).re ∧ (sample k : ℂ).re < ((k : ℝ) + 1) * ε :=
      hs_mem
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨{
    s := s
    bin := bin
    bin_measurable := hbin_meas
    pairwiseDisjoint := fun k₁ _ k₂ _ hne ↦ hdisj hne
    cover := hcov
    sample := sample
    sample_mem := hsample_mem
    width_bound := hwidth }⟩

private lemma spectralStep_sum_proj_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} [IsStarNormal T] {hT : IsSelfAdjoint T} {ε : ℝ}
    (d : SpectralStepData T hT ε) :
    ∑ k ∈ d.s, T.spectralPVM.proj (d.bin k) (d.bin_measurable k) = 1 := by
  let g : BoundedBorelFunction (spectrum ℂ T) :=
    ∑ k ∈ d.s, BoundedBorelFunction.indicator (d.bin k) (d.bin_measurable k) 1
  have hg_one : g = 1 := by
    ext z
    rw [BoundedBorelFunction.one_apply, boundedBorel_sum_apply]
    obtain ⟨k₀, hk₀, hzk₀⟩ := d.cover z
    rw [Finset.sum_eq_single k₀]
    · simp [hzk₀]
    · intro k hk hne
      have hdisj : Disjoint (d.bin k) (d.bin k₀) := d.pairwiseDisjoint hk hk₀ hne
      have hnot : z ∉ d.bin k := Set.disjoint_right.1 hdisj hzk₀
      simp [hnot]
    · intro habs; exact absurd hk₀ habs
  calc ∑ k ∈ d.s, T.spectralPVM.proj (d.bin k) (d.bin_measurable k)
      = ∑ k ∈ d.s,
          T.borelCalculus (BoundedBorelFunction.indicator (d.bin k) (d.bin_measurable k) 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [T.borelCalculus_indicator]
    _ = T.borelCalculus g := (map_sum T.borelCalculus _ d.s).symm
    _ = T.borelCalculus 1 := by rw [hg_one]
    _ = 1 := map_one T.borelCalculus

private lemma spectralStep_norm_sub_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} [IsStarNormal T] {hT : IsSelfAdjoint T} {ε : ℝ} (hε : 0 < ε)
    (d : SpectralStepData T hT ε) :
    ‖T - ∑ k ∈ d.s, (d.sample k : ℂ) • T.spectralPVM.proj (d.bin k) (d.bin_measurable k)‖ ≤
      ε := by
  let f_id : BoundedBorelFunction (spectrum ℂ T) :=
    BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))
  let g_step : BoundedBorelFunction (spectrum ℂ T) :=
    ∑ k ∈ d.s,
      (d.sample k : ℂ) • BoundedBorelFunction.indicator (d.bin k) (d.bin_measurable k) 1
  have hcalc : T.borelCalculus (f_id - g_step) =
      T - ∑ k ∈ d.s, (d.sample k : ℂ) • T.spectralPVM.proj (d.bin k) (d.bin_measurable k) := by
    rw [map_sub, T.borelCalculus_restrict_id, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, T.borelCalculus_indicator]
  rw [← hcalc]
  refine T.norm_borelCalculus_le hε.le fun z ↦ ?_
  obtain ⟨k₀, hk₀, hzk₀⟩ := d.cover z
  have hg_val : g_step z = (d.sample k₀ : ℂ) := by
    simp only [g_step, boundedBorel_sum_apply]
    rw [Finset.sum_eq_single k₀]
    · simp [hzk₀]
    · intro k hk hne
      have hdisj : Disjoint (d.bin k) (d.bin k₀) := d.pairwiseDisjoint hk hk₀ hne
      have hnot : z ∉ d.bin k := Set.disjoint_right.1 hdisj hzk₀
      simp [hnot]
    · intro habs; exact absurd hk₀ habs
  rw [BoundedBorelFunction.sub_apply, hg_val]
  simpa [f_id] using d.width_bound k₀ hk₀ z hzk₀

private lemma spectralStep_norm_unitary_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} [IsStarNormal T] {hT : IsSelfAdjoint T} {ε : ℝ}
    (d : SpectralStepData T hT ε) (c : ℤ → ℂ) (hc : ∀ k ∈ d.s, ‖c k‖ ≤ 1) :
    ‖∑ k ∈ d.s, c k • T.spectralPVM.proj (d.bin k) (d.bin_measurable k)‖ ≤ 1 := by
  let g_u : BoundedBorelFunction (spectrum ℂ T) :=
    ∑ k ∈ d.s, c k • BoundedBorelFunction.indicator (d.bin k) (d.bin_measurable k) 1
  have hcalc : T.borelCalculus g_u =
      ∑ k ∈ d.s, c k • T.spectralPVM.proj (d.bin k) (d.bin_measurable k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, T.borelCalculus_indicator]
  rw [← hcalc]
  refine T.norm_borelCalculus_le zero_le_one fun z ↦ ?_
  obtain ⟨k₀, hk₀, hzk₀⟩ := d.cover z
  have hg_val : g_u z = c k₀ := by
    simp only [g_u, boundedBorel_sum_apply]
    rw [Finset.sum_eq_single k₀]
    · simp [hzk₀]
    · intro k hk hne
      have hdisj : Disjoint (d.bin k) (d.bin k₀) := d.pairwiseDisjoint hk hk₀ hne
      have hnot : z ∉ d.bin k := Set.disjoint_right.1 hdisj hzk₀
      simp [hnot]
    · intro habs; exact absurd hk₀ habs
  rw [hg_val]
  exact hc k₀ hk₀

private lemma norm_exp_real_mul_I (r t : ℝ) :
    ‖Complex.exp ((r : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private lemma mul_norm_le_norm_sylvester_of_isSelfAdjoint_one
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {D : H₂ →L[ℂ] H₂} {A : H₁ →L[ℂ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    (hsep : ∀ μ ∈ spectrum ℂ D, ∀ ν ∈ spectrum ℂ A, 1 ≤ ‖μ - ν‖)
    (X : H₁ →L[ℂ] H₂) :
    (2 / Real.pi) * ‖X‖ ≤ ‖D.sylvester A X‖ := by
  classical
  by_cases hnt : Nontrivial H₁ ∧ Nontrivial H₂
  swap
  · have hX0 : X = 0 := by
      ext v
      rcases not_and_or.1 hnt with h1 | h2
      · have : Subsingleton H₁ := not_nontrivial_iff_subsingleton.1 h1
        rw [Subsingleton.elim v 0, map_zero]; simp
      · have : Subsingleton H₂ := not_nontrivial_iff_subsingleton.1 h2
        exact Subsingleton.elim _ _
    simp [hX0]
  have hN1 : Nontrivial H₁ := hnt.1
  have hN2 : Nontrivial H₂ := hnt.2
  have hD_norm : IsStarNormal D := hD.isStarNormal
  have hA_norm : IsStarNormal A := hA.isStarNormal
  suffices hpi : ∀ ε : ℝ, 0 < ε → ‖X‖ ≤ (Real.pi / 2) * (‖D.sylvester A X‖ + 2 * ε * ‖X‖) by
    have hmain : ‖X‖ ≤ (Real.pi / 2) * ‖D.sylvester A X‖ := by
      by_contra! hlt
      have hXpos : 0 < ‖X‖ :=
        lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hlt
      let gap : ℝ := ‖X‖ - (Real.pi / 2) * ‖D.sylvester A X‖
      have hgap : 0 < gap := sub_pos.mpr hlt
      let ε : ℝ := gap / (2 * Real.pi * ‖X‖)
      have hε : 0 < ε := by positivity
      have hbound := hpi ε hε
      have hmul : (Real.pi / 2) * (2 * ε * ‖X‖) = gap / 2 := by
        simp only [ε]
        field_simp [Real.pi_ne_zero, hXpos.ne']
      have hgap_def : gap = ‖X‖ - (Real.pi / 2) * ‖D.sylvester A X‖ := rfl
      have hsum : Real.pi / 2 * (‖D.sylvester A X‖ + 2 * ε * ‖X‖) =
          Real.pi / 2 * ‖D.sylvester A X‖ + gap / 2 := by
        rw [mul_add, hmul]
      linarith [hgap_def]
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    linarith
  intro ε hε
  obtain ⟨dD⟩ := build_spectralStepData D hD hε
  obtain ⟨dA⟩ := build_spectralStepData A hA hε
  let P : ℤ → H₂ →L[ℂ] H₂ := fun i ↦ D.spectralPVM.proj (dD.bin i) (dD.bin_measurable i)
  let Q : ℤ → H₁ →L[ℂ] H₁ := fun j ↦ A.spectralPVM.proj (dA.bin j) (dA.bin_measurable j)
  let α : ℤ → ℝ := fun i ↦ (dD.sample i : ℂ).re
  let β : ℤ → ℝ := fun j ↦ (dA.sample j : ℂ).re
  have hα_eq : ∀ i, ((α i : ℝ) : ℂ) = (dD.sample i : ℂ) := fun i ↦
    (hD.mem_spectrum_eq_re (dD.sample i).2).symm
  have hβ_eq : ∀ j, ((β j : ℝ) : ℂ) = (dA.sample j : ℂ) := fun j ↦
    (hA.mem_spectrum_eq_re (dA.sample j).2).symm
  let D_ε : H₂ →L[ℂ] H₂ := ∑ i ∈ dD.s, (dD.sample i : ℂ) • P i
  let A_ε : H₁ →L[ℂ] H₁ := ∑ j ∈ dA.s, (dA.sample j : ℂ) • Q j
  let C_ε : H₁ →L[ℂ] H₂ := D_ε.sylvester A_ε X
  have hD_diff : ‖D - D_ε‖ ≤ ε := spectralStep_norm_sub_le hε dD
  have hA_diff : ‖A - A_ε‖ ≤ ε := spectralStep_norm_sub_le hε dA
  have hC_bound : ‖C_ε‖ ≤ ‖D.sylvester A X‖ + 2 * ε * ‖X‖ := by
    have hsplit : C_ε = D.sylvester A X - ((D - D_ε) ∘L X - X ∘L (A - A_ε)) := by
      simp only [C_ε, sylvester_apply, sub_comp, comp_sub]
      abel
    rw [hsplit]
    calc ‖D.sylvester A X - ((D - D_ε) ∘L X - X ∘L (A - A_ε))‖
        ≤ ‖D.sylvester A X‖ + ‖(D - D_ε) ∘L X - X ∘L (A - A_ε)‖ := norm_sub_le _ _
      _ ≤ ‖D.sylvester A X‖ + (‖(D - D_ε) ∘L X‖ + ‖X ∘L (A - A_ε)‖) :=
          add_le_add le_rfl (norm_sub_le _ _)
      _ ≤ ‖D.sylvester A X‖ + (‖D - D_ε‖ * ‖X‖ + ‖X‖ * ‖A - A_ε‖) := by
          gcongr <;> exact opNorm_comp_le _ _
      _ ≤ ‖D.sylvester A X‖ + (ε * ‖X‖ + ‖X‖ * ε) := by gcongr
      _ = ‖D.sylvester A X‖ + 2 * ε * ‖X‖ := by ring
  have hP_mul : ∀ i ∈ dD.s, ∀ i' ∈ dD.s, P i ∘L P i' = if i = i' then P i else 0 := by
    intro i hi i' hi'
    rw [← ContinuousLinearMap.mul_def]
    split_ifs with heq
    · subst heq; exact D.spectralPVM.proj_idem _ _
    · exact D.spectralPVM.proj_mul_eq_zero_of_disjoint _ _ (dD.pairwiseDisjoint hi hi' heq)
  have hQ_mul : ∀ j' ∈ dA.s, ∀ j ∈ dA.s, Q j' ∘L Q j = if j' = j then Q j else 0 := by
    intro j' hj' j hj
    rw [← ContinuousLinearMap.mul_def]
    split_ifs with heq
    · subst heq; exact A.spectralPVM.proj_idem _ _
    · exact A.spectralPVM.proj_mul_eq_zero_of_disjoint _ _ (dA.pairwiseDisjoint hj' hj heq)
  have hPCQ : ∀ i ∈ dD.s, ∀ j ∈ dA.s,
      P i ∘L C_ε ∘L Q j = ((α i - β j : ℝ) : ℂ) • (P i ∘L X ∘L Q j) := by
    intro i hi j hj
    have hPD : P i ∘L D_ε = (dD.sample i : ℂ) • P i := by
      rw [clm_comp_sum]
      rw [Finset.sum_eq_single i]
      · rw [comp_smul, hP_mul i hi i hi, ite_eq_left rfl]
      · intro i' hi' hne
        rw [comp_smul, hP_mul i hi i' hi', ite_eq_right (Ne.symm hne), smul_zero]
      · intro hnot; exact absurd hi hnot
    have hAQ : A_ε ∘L Q j = (dA.sample j : ℂ) • Q j := by
      rw [clm_sum_comp]
      rw [Finset.sum_eq_single j]
      · rw [smul_comp, hQ_mul j hj j hj, ite_eq_left rfl]
      · intro j' hj' hne
        rw [smul_comp, hQ_mul j' hj' j hj, ite_eq_right hne, smul_zero]
      · intro hnot; exact absurd hj hnot
    calc P i ∘L C_ε ∘L Q j
        = P i ∘L (D_ε ∘L X - X ∘L A_ε) ∘L Q j := by rw [show C_ε = D_ε ∘L X - X ∘L A_ε from
            sylvester_apply D_ε A_ε X]
      _ = (P i ∘L D_ε) ∘L X ∘L Q j - P i ∘L X ∘L (A_ε ∘L Q j) := by
          simp only [sub_comp, comp_sub, comp_assoc]
      _ = (dD.sample i : ℂ) • (P i ∘L X ∘L Q j) - (dA.sample j : ℂ) • (P i ∘L X ∘L Q j) := by
          rw [hPD, hAQ, smul_comp, comp_smul, comp_smul]
      _ = ((α i - β j : ℝ) : ℂ) • (P i ∘L X ∘L Q j) := by
          rw [← sub_smul, ← hα_eq i, ← hβ_eq j, ← Complex.ofReal_sub]
  have hsep_ij : ∀ i ∈ dD.s, ∀ j ∈ dA.s, 1 ≤ |α i - β j| := by
    intro i _ j _
    have h := hsep (dD.sample i : ℂ) (dD.sample i).2 (dA.sample j : ℂ) (dA.sample j).2
    rwa [← hα_eq i, ← hβ_eq j, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have hX_sum : X = ∑ i ∈ dD.s, ∑ j ∈ dA.s,
      ((α i - β j : ℝ) : ℂ)⁻¹ • (P i ∘L C_ε ∘L Q j) := by
    have hsum_pq : ∑ i ∈ dD.s, ∑ j ∈ dA.s, P i ∘L X ∘L Q j = X := by
      have hP1 : ∑ i ∈ dD.s, P i = 1 := spectralStep_sum_proj_eq_one dD
      have hQ1 : ∑ j ∈ dA.s, Q j = 1 := spectralStep_sum_proj_eq_one dA
      calc ∑ i ∈ dD.s, ∑ j ∈ dA.s, P i ∘L X ∘L Q j
          = ∑ i ∈ dD.s, P i ∘L X ∘L (∑ j ∈ dA.s, Q j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← clm_comp_sum, ← clm_comp_sum]
        _ = (∑ i ∈ dD.s, P i) ∘L X ∘L (∑ j ∈ dA.s, Q j) := by rw [← clm_sum_comp]
        _ = 1 ∘L X ∘L 1 := by rw [hP1, hQ1]
        _ = X := by simp only [one_def, id_comp, comp_id]
    symm
    calc ∑ i ∈ dD.s, ∑ j ∈ dA.s, ((α i - β j : ℝ) : ℂ)⁻¹ • (P i ∘L C_ε ∘L Q j)
        = ∑ i ∈ dD.s, ∑ j ∈ dA.s, P i ∘L X ∘L Q j := by
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : ((α i - β j : ℝ) : ℂ) ≠ 0 := by
            have habs : 1 ≤ |α i - β j| := hsep_ij i hi j hj
            exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (by linarith))
          rw [hPCQ i hi j hj, smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = X := hsum_pq
  let U_D : ℝ → H₂ →L[ℂ] H₂ := fun t ↦
    ∑ i ∈ dD.s, Complex.exp ((α i : ℂ) * (t : ℂ) * Complex.I) • P i
  let U_A : ℝ → H₁ →L[ℂ] H₁ := fun t ↦
    ∑ j ∈ dA.s, Complex.exp (-((β j : ℂ) * (t : ℂ) * Complex.I)) • Q j
  let F : ℝ → H₁ →L[ℂ] H₂ := fun t ↦ U_D t ∘L C_ε ∘L U_A t
  have hF_expand : ∀ t : ℝ, F t = ∑ i ∈ dD.s, ∑ j ∈ dA.s,
      Complex.exp (((α i - β j : ℝ) : ℂ) * (t : ℂ) * Complex.I) • (P i ∘L C_ε ∘L Q j) := by
    intro t
    calc F t
        = (∑ i ∈ dD.s, Complex.exp ((α i : ℂ) * (t : ℂ) * Complex.I) • P i) ∘L C_ε ∘L
            (∑ j ∈ dA.s, Complex.exp (-((β j : ℂ) * (t : ℂ) * Complex.I)) • Q j) := rfl
      _ = ∑ i ∈ dD.s, (Complex.exp ((α i : ℂ) * (t : ℂ) * Complex.I) • P i) ∘L C_ε ∘L
            (∑ j ∈ dA.s, Complex.exp (-((β j : ℂ) * (t : ℂ) * Complex.I)) • Q j) := by
          rw [clm_sum_comp]
      _ = ∑ i ∈ dD.s, ∑ j ∈ dA.s,
            (Complex.exp ((α i : ℂ) * (t : ℂ) * Complex.I) • P i) ∘L C_ε ∘L
              (Complex.exp (-((β j : ℂ) * (t : ℂ) * Complex.I)) • Q j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← clm_comp_sum, ← clm_comp_sum]
      _ = ∑ i ∈ dD.s, ∑ j ∈ dA.s,
            Complex.exp (((α i - β j : ℝ) : ℂ) * (t : ℂ) * Complex.I) • (P i ∘L C_ε ∘L Q j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_comp, comp_smul, comp_smul, smul_smul, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hint_scalar : ∀ x : ℝ,
      Integrable fun t : ℝ ↦ Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) *
        TauCeti.HaagerupZsido.reciprocalKernel t := fun x ↦
    TauCeti.HaagerupZsido.integrable_reciprocalKernel.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun t ↦ by rw [norm_exp_real_mul_I])
  have hint_term : ∀ i ∈ dD.s, ∀ j ∈ dA.s,
      Integrable fun t : ℝ ↦
        (Complex.exp (((α i - β j : ℝ) : ℂ) * (t : ℂ) * Complex.I) *
          TauCeti.HaagerupZsido.reciprocalKernel t) • (P i ∘L C_ε ∘L Q j) := fun i _ j _ ↦
    (hint_scalar (α i - β j)).smul_const _
  have hF_int : ∫ t : ℝ, TauCeti.HaagerupZsido.reciprocalKernel t • F t = X := by
    have hpt : (fun t : ℝ ↦ TauCeti.HaagerupZsido.reciprocalKernel t • F t) =
        fun t : ℝ ↦ ∑ i ∈ dD.s, ∑ j ∈ dA.s,
          (Complex.exp (((α i - β j : ℝ) : ℂ) * (t : ℂ) * Complex.I) *
            TauCeti.HaagerupZsido.reciprocalKernel t) • (P i ∘L C_ε ∘L Q j) := by
      ext1 t
      rw [hF_expand t, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hpt, MeasureTheory.integral_finsetSum dD.s (fun i hi ↦
      integrable_finsetSum dA.s fun j hj ↦ hint_term i hi j hj)]
    rw [hX_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [MeasureTheory.integral_finsetSum dA.s fun j hj ↦ hint_term i hi j hj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_smul_const,
      TauCeti.HaagerupZsido.integral_exp_mul_I_mul_reciprocalKernel (hsep_ij i hi j hj)]
  have hF_bound : ∀ t : ℝ, ‖F t‖ ≤ ‖C_ε‖ := fun t ↦ by
    have hUD : ‖U_D t‖ ≤ 1 :=
      spectralStep_norm_unitary_le_one dD _ fun i _ ↦ (norm_exp_real_mul_I (α i) t).le
    have hUA : ‖U_A t‖ ≤ 1 :=
      spectralStep_norm_unitary_le_one dA _ fun j _ ↦ by
        have h : -((β j : ℂ) * (t : ℂ) * Complex.I) =
            (((-β j : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h, norm_exp_real_mul_I]
    calc ‖F t‖ = ‖U_D t ∘L C_ε ∘L U_A t‖ := rfl
      _ ≤ ‖U_D t‖ * ‖C_ε ∘L U_A t‖ := opNorm_comp_le _ _
      _ ≤ 1 * (‖C_ε‖ * ‖U_A t‖) :=
          mul_le_mul hUD (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖C_ε‖ * 1) := by gcongr
      _ = ‖C_ε‖ := by ring
  calc ‖X‖ = ‖∫ t : ℝ, TauCeti.HaagerupZsido.reciprocalKernel t • F t‖ := by rw [hF_int]
    _ ≤ Real.pi / 2 * ‖C_ε‖ :=
        TauCeti.HaagerupZsido.norm_integral_reciprocalKernel_smul_le
          (.of_forall hF_bound)
    _ ≤ Real.pi / 2 * (‖D.sylvester A X‖ + 2 * ε * ‖X‖) := by gcongr

end SpectralGridApprox

section MainBounds

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Albeverio–Makarov–Motovilov / Haagerup–Zsidó Sylvester norm bound (complex Hilbert spaces).**
If `D : H₂ →L[ℂ] H₂` and `A : H₁ →L[ℂ] H₁` are bounded self-adjoint operators on complete complex
Hilbert spaces whose spectra are separated by `δ > 0`, then
`(2 / Real.pi) * δ * ‖X‖ ≤ ‖D.sylvester A X‖` for every bounded operator `X : H₁ →L[ℂ] H₂`. -/
theorem mul_norm_le_norm_sylvester_of_isSelfAdjoint
    {D : H₂ →L[ℂ] H₂} {A : H₁ →L[ℂ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ μ ∈ spectrum ℂ D, ∀ ν ∈ spectrum ℂ A, δ ≤ ‖μ - ν‖)
    (X : H₁ →L[ℂ] H₂) :
    (2 / Real.pi) * δ * ‖X‖ ≤ ‖D.sylvester A X‖ := by
  let r : ℝ := δ⁻¹
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hδ.ne')
  let D' : H₂ →L[ℂ] H₂ := (r : ℂ) • D
  let A' : H₁ →L[ℂ] H₁ := (r : ℂ) • A
  have hD' : IsSelfAdjoint D' := isSelfAdjoint_real_smul hD r
  have hA' : IsSelfAdjoint A' := isSelfAdjoint_real_smul hA r
  have hsep' : ∀ μ ∈ spectrum ℂ D', ∀ ν ∈ spectrum ℂ A', 1 ≤ ‖μ - ν‖ := fun μ hμ ν hν ↦ by
    have hμ' : (δ : ℂ) * μ ∈ spectrum ℂ D := by
      simpa [r, Complex.ofReal_inv, inv_inv] using
        smul_mem_spectrum_of_mem_spectrum_smul hr hμ
    have hν' : (δ : ℂ) * ν ∈ spectrum ℂ A := by
      simpa [r, Complex.ofReal_inv, inv_inv] using
        smul_mem_spectrum_of_mem_spectrum_smul hr hν
    have h := hsep ((δ : ℂ) * μ) hμ' ((δ : ℂ) * ν) hν'
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h
    exact (le_mul_iff_one_le_right hδ).1 (by linarith)
  have hbound := mul_norm_le_norm_sylvester_of_isSelfAdjoint_one hD' hA' hsep' X
  have hsylv : D'.sylvester A' X = (r : ℂ) • D.sylvester A X := by
    simp only [D', A', sylvester_apply, smul_comp, comp_smul, smul_sub]
  rw [hsylv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound hδ.le
  have hlhs : δ * ((2 / Real.pi) * ‖X‖) = (2 / Real.pi) * δ * ‖X‖ := by ring
  have hrhs : δ * (r * ‖D.sylvester A X‖) = ‖D.sylvester A X‖ := by
    rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  linarith

/-- **Sylvester inverse norm bound (complex Hilbert spaces).** If `D : H₂ →L[ℂ] H₂` and
`A : H₁ →L[ℂ] H₁` are bounded self-adjoint operators on complete complex Hilbert spaces whose
spectra are separated by `δ > 0`, then the inverse of `D.sylvester A` from Rosenblum's theorem
satisfies `‖(D.sylvester A)⁻¹‖ ≤ Real.pi / (2 * δ)`. -/
theorem norm_sylvester_inv_le_of_isSelfAdjoint
    {D : H₂ →L[ℂ] H₂} {A : H₁ →L[ℂ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ μ ∈ spectrum ℂ D, ∀ ν ∈ spectrum ℂ A, δ ≤ ‖μ - ν‖) :
    ‖(↑(isUnit_sylvester_of_disjoint_spectrum
        (disjoint_spectrum_of_sep hδ hsep)).unit⁻¹ :
        (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ ≤ Real.pi / (2 * δ) := by
  set hu := isUnit_sylvester_of_disjoint_spectrum (disjoint_spectrum_of_sep hδ hsep)
  set invOp : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂) := ↑hu.unit⁻¹
  refine opNorm_le_bound _ (by positivity) fun Y ↦ ?_
  have hright : D.sylvester A (invOp Y) = Y := DFunLike.congr_fun hu.mul_val_inv Y
  have hlow := mul_norm_le_norm_sylvester_of_isSelfAdjoint hD hA hδ hsep (invOp Y)
  rw [hright] at hlow
  have hpos : 0 < (2 / Real.pi) * δ := by positivity
  calc ‖invOp Y‖ = ((2 / Real.pi) * δ)⁻¹ * ((2 / Real.pi) * δ * ‖invOp Y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ ((2 / Real.pi) * δ)⁻¹ * ‖Y‖ := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = Real.pi / (2 * δ) * ‖Y‖ := by
        congr 1; field_simp [Real.pi_ne_zero, hδ.ne']

/-- **Set-distance Sylvester lower bound.** On nontrivial complete complex Hilbert spaces, if `D`
and `A` are bounded self-adjoint operators with disjoint spectra, then
`(2 / Real.pi) * Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) * ‖X‖ ≤ ‖D.sylvester A X‖`. -/
theorem mul_infSetDist_norm_le_norm_sylvester_of_isSelfAdjoint
    [Nontrivial H₁] [Nontrivial H₂]
    {D : H₂ →L[ℂ] H₂} {A : H₁ →L[ℂ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    (hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A)) (X : H₁ →L[ℂ] H₂) :
    (2 / Real.pi) * Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) * ‖X‖ ≤
      ‖D.sylvester A X‖ :=
  mul_norm_le_norm_sylvester_of_isSelfAdjoint hD hA
    (pos_infSetDist_spectrum_of_disjoint hdisj)
    (fun μ hμ ν hν ↦ (Metric.infSetDist_le_dist_of_mem hμ hν).trans_eq (Complex.dist_eq μ ν))
    X

/-- **Set-distance Sylvester inverse norm bound.** On nontrivial complete complex Hilbert spaces, if
`D` and `A` are bounded self-adjoint operators with disjoint spectra, then
`‖(D.sylvester A)⁻¹‖ ≤ Real.pi / (2 * Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A))`. -/
theorem norm_sylvester_inv_le_infSetDist_of_isSelfAdjoint
    [Nontrivial H₁] [Nontrivial H₂]
    {D : H₂ →L[ℂ] H₂} {A : H₁ →L[ℂ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    (hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A)) :
    ‖(↑(isUnit_sylvester_of_disjoint_spectrum hdisj).unit⁻¹ :
        (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ ≤
      Real.pi / (2 * Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A)) :=
  norm_sylvester_inv_le_of_isSelfAdjoint hD hA
    (pos_infSetDist_spectrum_of_disjoint hdisj)
    (fun μ hμ ν hν ↦ (Metric.infSetDist_le_dist_of_mem hμ hν).trans_eq (Complex.dist_eq μ ν))

end MainBounds

section RealHilbertTransfer

private lemma mem_spectrum_real_of_mem_spectrum_complexifyL2 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z ∈ spectrum ℂ T.complexifyL2) : z.re ∈ spectrum ℝ T := by
  have hTc : IsSelfAdjoint T.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hT
  have hz_re : (z.re : ℂ) ∈ spectrum ℂ T.complexifyL2 := (hTc.mem_spectrum_eq_re hz) ▸ hz
  rw [← spectrum_complexifyL2 hT]
  exact hTc.coe_mem_spectrum_complex.mp hz_re

/-- **Albeverio–Makarov–Motovilov / Haagerup–Zsidó Sylvester norm bound (real Hilbert spaces).**
If `D : H₂ →L[ℝ] H₂` and `A : H₁ →L[ℝ] H₁` are bounded self-adjoint operators on complete real
Hilbert spaces whose real spectra are separated by `δ > 0`, then
`(2 / Real.pi) * δ * ‖X‖ ≤ ‖D.sylvester A X‖` for every `X : H₁ →L[ℝ] H₂`. -/
theorem mul_norm_le_norm_sylvester_real_of_isSelfAdjoint
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {D : H₂ →L[ℝ] H₂} {A : H₁ →L[ℝ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ μ ∈ spectrum ℝ D, ∀ ν ∈ spectrum ℝ A, δ ≤ |μ - ν|)
    (X : H₁ →L[ℝ] H₂) :
    (2 / Real.pi) * δ * ‖X‖ ≤ ‖D.sylvester A X‖ := by
  have hDc : IsSelfAdjoint D.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hD
  have hAc : IsSelfAdjoint A.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hA
  have hsepC : ∀ μ ∈ spectrum ℂ D.complexifyL2, ∀ ν ∈ spectrum ℂ A.complexifyL2,
      δ ≤ ‖μ - ν‖ := fun μ hμ ν hν ↦ by
    have hμ' : μ.re ∈ spectrum ℝ D := mem_spectrum_real_of_mem_spectrum_complexifyL2 hD hμ
    have hν' : ν.re ∈ spectrum ℝ A := mem_spectrum_real_of_mem_spectrum_complexifyL2 hA hν
    rw [hDc.mem_spectrum_eq_re hμ, hAc.mem_spectrum_eq_re hν, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hsep μ.re hμ' ν.re hν'
  have hbound := mul_norm_le_norm_sylvester_of_isSelfAdjoint hDc hAc hδ hsepC X.complexifyL2
  rwa [sylvester_complexifyL2, norm_complexifyL2, norm_complexifyL2] at hbound

end RealHilbertTransfer

section Witnesses

private lemma isSelfAdjoint_diagTwoOp (a b : ℝ) :
    IsSelfAdjoint (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ)) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x, y⟫_ℂ =
    ⟪x, LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y⟫_ℂ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  have hx0 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 0 = (a : ℂ) * x.ofLp 0 :=
    LinearPMap.diagTwoOp_apply_zero _ _ x
  have hx1 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 1 = (b : ℂ) * x.ofLp 1 :=
    LinearPMap.diagTwoOp_apply_one _ _ x
  have hy0 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 0 = (a : ℂ) * y.ofLp 0 :=
    LinearPMap.diagTwoOp_apply_zero _ _ y
  have hy1 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 1 = (b : ℂ) * y.ofLp 1 :=
    LinearPMap.diagTwoOp_apply_one _ _ y
  have h1 : y.ofLp 0 * star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 0 =
      y.ofLp 0 * ((a : ℂ) * star (x.ofLp 0)) := by
    refine congrArg (y.ofLp 0 * ·) ?_
    calc star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 0
        = star ((a : ℂ) * x.ofLp 0) := congrArg star hx0
      _ = (a : ℂ) * star (x.ofLp 0) := by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  have h2 : y.ofLp 1 * star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 1 =
      y.ofLp 1 * ((b : ℂ) * star (x.ofLp 1)) := by
    refine congrArg (y.ofLp 1 * ·) ?_
    calc star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 1
        = star ((b : ℂ) * x.ofLp 1) := congrArg star hx1
      _ = (b : ℂ) * star (x.ofLp 1) := by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  have h3 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 0 * star (x.ofLp 0) =
      ((a : ℂ) * y.ofLp 0) * star (x.ofLp 0) := by rw [hy0]
  have h4 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 1 * star (x.ofLp 1) =
      ((b : ℂ) * y.ofLp 1) * star (x.ofLp 1) := by rw [hy1]
  change y.ofLp 0 * star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 0 +
      y.ofLp 1 * star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 1 =
      (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 0 * star (x.ofLp 0) +
      (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 1 * star (x.ofLp 1)
  rw [h1, h2, h3, h4]
  ring

private lemma norm_diagTwoOp_one_zero : ‖LinearPMap.diagTwoOp 1 0‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, LinearPMap.diagTwoOp_apply_zero, LinearPMap.diagTwoOp_apply_one,
      one_mul, zero_mul, norm_zero, sq, mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  · let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₀]
    have hmap : LinearPMap.diagTwoOp 1 0 e₀ = e₀ := by
      ext i; fin_cases i <;> simp [e₀]
    simpa [he₀, hmap] using (LinearPMap.diagTwoOp 1 0).le_opNorm e₀

/-- **Positive Sylvester norm-bound witness on `EuclideanSpace ℂ (Fin 2)`.** The self-adjoint
diagonal operators `D = diag(3, 4)` and `A = diag(1, 2)` have disjoint spectra `{3, 4}` and
`{1, 2}` at infimal separation `1`, satisfy `(2 / π) * ‖X‖ ≤ ‖D.sylvester A X‖` for all `X`, and
have `‖(D.sylvester A)⁻¹‖ ≤ π / 2`. -/
theorem sylvesterNormBound_finTwo_pos_witness :
    let D := LinearPMap.diagTwoOp 3 4
    let A := LinearPMap.diagTwoOp 1 2
    IsSelfAdjoint D ∧ IsSelfAdjoint A ∧
      Disjoint (spectrum ℂ D) (spectrum ℂ A) ∧
      Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) = 1 ∧
      (∀ X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        (2 / Real.pi) * ‖X‖ ≤ ‖D.sylvester A X‖) ∧
      ∀ hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A),
        ‖(↑(isUnit_sylvester_of_disjoint_spectrum hdisj).unit⁻¹ :
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
            (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖ ≤ Real.pi / 2 := by
  intro D A
  have hD : IsSelfAdjoint D := by
    simpa [D] using isSelfAdjoint_diagTwoOp 3 4
  have hA : IsSelfAdjoint A := by
    simpa [A] using isSelfAdjoint_diagTwoOp 1 2
  have hspecD : spectrum ℂ D = {(3 : ℂ), 4} := by
    rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
  have hspecA : spectrum ℂ A = {(1 : ℂ), 2} := by
    rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
  have hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A) := by
    rw [hspecD, hspecA, Set.disjoint_left]
    rintro z (rfl | rfl) (h | h) <;> norm_num at h
  have hdist : Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) = 1 := by
    have hneD : (spectrum ℂ D).Nonempty := ⟨3, by rw [hspecD]; simp⟩
    have hneA : (spectrum ℂ A).Nonempty := ⟨1, by rw [hspecA]; simp⟩
    refine le_antisymm ?_ ?_
    · have h32 : Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) ≤ dist (3 : ℂ) 2 :=
        Metric.infSetDist_le_dist_of_mem (by rw [hspecD]; simp) (by rw [hspecA]; simp)
      simpa [Complex.dist_eq, show (3 : ℂ) - 2 = 1 by norm_num] using h32
    · refine (Metric.le_infSetDist_iff hneD hneA).2 ?_
      rw [hspecD, hspecA]
      rintro z (rfl | rfl) w (rfl | rfl) <;>
        simp [Complex.dist_eq, show (3 : ℂ) - 1 = (2 : ℝ) by norm_num,
          show (3 : ℂ) - 2 = (1 : ℝ) by norm_num,
          show (4 : ℂ) - 1 = (3 : ℝ) by norm_num,
          show (4 : ℂ) - 2 = (2 : ℝ) by norm_num]
  refine ⟨hD, hA, hdisj, hdist, fun X ↦ ?_, fun hdisj' ↦ ?_⟩
  · simpa [hdist] using mul_infSetDist_norm_le_norm_sylvester_of_isSelfAdjoint hD hA hdisj X
  · simpa [hdist] using norm_sylvester_inv_le_infSetDist_of_isSelfAdjoint hD hA hdisj'

/-- **Sharpness witness on `EuclideanSpace ℂ (Fin 2)`.** First, when spectral separation fails
(`D = diag(1, 2)` and `A = diag(1, 0)` share eigenvalue `1`), `D` and `A` are self-adjoint and
`X = diag(1, 0) ≠ 0` satisfies `D.sylvester A X = 0`, so no positive lower bound holds and
`D.sylvester A` is not invertible. Second, for every `δ > 0`, `D_δ = diag(δ, δ + 1)` and
`A₀ = diag(0, -1)` are self-adjoint with spectra separated by `δ`, yet `X = diag(1, 0)` achieves
`‖D_δ.sylvester A₀ X‖ = δ * ‖X‖`, so `δ⁻¹ ≤ ‖(D_δ.sylvester A₀)⁻¹‖`. -/
theorem sylvesterNormBound_finTwo_sharpness_witness :
    (IsSelfAdjoint (LinearPMap.diagTwoOp 1 2) ∧ IsSelfAdjoint (LinearPMap.diagTwoOp 1 0) ∧
      LinearPMap.diagTwoOp 1 0 ≠ 0 ∧
      (LinearPMap.diagTwoOp 1 2).sylvester (LinearPMap.diagTwoOp 1 0)
        (LinearPMap.diagTwoOp 1 0) = 0 ∧
      ¬ IsUnit ((LinearPMap.diagTwoOp 1 2).sylvester (LinearPMap.diagTwoOp 1 0))) ∧
    (∀ δ : ℝ, 0 < δ →
      let Dδ := LinearPMap.diagTwoOp (δ : ℂ) ((δ + 1 : ℝ) : ℂ)
      let A₀ := LinearPMap.diagTwoOp 0 (-1)
      IsSelfAdjoint Dδ ∧ IsSelfAdjoint A₀ ∧
        (∀ μ ∈ spectrum ℂ Dδ, ∀ ν ∈ spectrum ℂ A₀, δ ≤ ‖μ - ν‖) ∧
        ∀ hdisj : Disjoint (spectrum ℂ Dδ) (spectrum ℂ A₀),
          δ⁻¹ ≤ ‖(↑(isUnit_sylvester_of_disjoint_spectrum hdisj).unit⁻¹ :
            (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
              (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun δ hδ ↦ ?_⟩
  · simpa using isSelfAdjoint_diagTwoOp 1 2
  · simpa using isSelfAdjoint_diagTwoOp 1 0
  · exact not_isUnit_sylvester_diagTwoOp_witness
  · intro Dδ A₀
    have hDδ : IsSelfAdjoint Dδ := isSelfAdjoint_diagTwoOp δ (δ + 1)
    have hA₀ : IsSelfAdjoint A₀ := by
      simpa [A₀] using isSelfAdjoint_diagTwoOp 0 (-1)
    have hspecD : spectrum ℂ Dδ = {(δ : ℂ), ((δ + 1 : ℝ) : ℂ)} := by
      rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    have hspecA : spectrum ℂ A₀ = {(0 : ℂ), -1} := by
      rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    have hsep : ∀ μ ∈ spectrum ℂ Dδ, ∀ ν ∈ spectrum ℂ A₀, δ ≤ ‖μ - ν‖ := by
      rw [hspecD, hspecA]
      rintro μ (rfl | rfl) ν (rfl | rfl)
      · simp [Complex.norm_real, Real.norm_of_nonneg hδ.le]
      · rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
    refine ⟨hDδ, hA₀, hsep, fun hdisj ↦ ?_⟩
    set invOp : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      ↑(isUnit_sylvester_of_disjoint_spectrum hdisj).unit⁻¹
    let X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearPMap.diagTwoOp 1 0
    have hsylvX : Dδ.sylvester A₀ X = (δ : ℂ) • X := by
      rw [sylvester_apply]; ext x i; fin_cases i <;> simp [Dδ, A₀, X]
    have hinv_eq : invOp ((δ : ℂ) • X) = X := by
      rw [← hsylvX]
      exact DFunLike.congr_fun (isUnit_sylvester_of_disjoint_spectrum hdisj).val_inv_mul X
    have hnorm_smul : ‖(δ : ℂ) • X‖ = δ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le, norm_diagTwoOp_one_zero,
        mul_one]
    have hle := invOp.le_opNorm ((δ : ℂ) • X)
    rw [hinv_eq, hnorm_smul, norm_diagTwoOp_one_zero] at hle
    rw [← one_div, div_le_iff₀ hδ]
    exact hle

end Witnesses

end ContinuousLinearMap

end
