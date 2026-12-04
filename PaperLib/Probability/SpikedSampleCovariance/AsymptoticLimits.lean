module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.SpikedSampleCovariance.SilversteinEdge

import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPasturProof
import PaperLib.Probability.SpikedSampleCovariance.SpectralEdge
import TauCeti.Analysis.Matrix.SpectralMeasure.WeakConvergence

/-!
# Anisotropic Marchenko–Pastur Bulk Law and Generalized BBP Eigenvalue Phase Transition

This module develops the population-ensemble predicates and canonical asymptotic limit theorems
for high-dimensional anisotropic and generalized spiked sample covariance matrices
`S_k(ω) = A_k^{1/2} S(Z_k(ω)) A_k^{1/2}` (`Matrix.anisotropicSampleCovariance`) under bounded
fourth moments:

1. **Under standard Lean axioms, population covariance predicates and witnesses**:
   `ProbabilityTheory.IsAnisotropicPopulation`, `ProbabilityTheory.IsSpikedPopulation`,
   `ProbabilityTheory.IsIsotropicSpikedPopulation`,
   `ProbabilityTheory.IsSpikedPopulation.isAnisotropicPopulation`,
   `ProbabilityTheory.canonicalSpikedDiagVec`, and positive/negative non-vacuity witnesses.
2. **Canonical proved megatheorems**:
   - `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur`
     (Marchenko–Pastur, 1967; Silverstein, 1995, Theorem 1.1);
   - `ProbabilityTheory.spiked_sampleCovariance_bbp_phaseTransition_ae`
     (Baik–Silverstein, 2006; Bai–Yao, 2008, 2012; Yao–Zheng–Bai, 2015, Theorem 11.3).
3. **Standard `@[megatheorem_corollary]` consequences**: pointwise a.s. CDF convergence,
   in-probability LSD convergence, spiked and isotropic-spiked specializations (both a.s. and
   `TendstoInMeasure`, including the unified `isotropicSpikeSampleLimit` form), and concrete
   Rademacher evaluations (`16 / 3` and `4`).
4. **Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples**:
   unconditional proofs under standard Lean axioms of both megatheorem conclusions for `A_k = 0`
   and `A_k = diag(α₀, 0, …, 0)` (`α₀ > 0`),
   and counterexamples under standard Lean axioms showing sharpness of entry independence and the
   no-outlier bulk edge
   condition `λ_r(A_k) → upperSupportEdge H`.

## Main declarations

- `ProbabilityTheory.IsAnisotropicPopulation`, `ProbabilityTheory.IsSpikedPopulation`,
  `ProbabilityTheory.IsIsotropicSpikedPopulation`,
  `ProbabilityTheory.IsSpikedPopulation.isAnisotropicPopulation`,
  `ProbabilityTheory.canonicalSpikedDiagVec`,
  `ProbabilityTheory.isIsotropicSpikedPopulation_canonicalSpikedDiag`.
- `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur`,
  `ProbabilityTheory.spiked_sampleCovariance_bbp_phaseTransition_ae`.
- `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_cdf`,
  `ProbabilityTheory.anisotropic_sampleCovariance_hasLimitingSpectralDistributionInProb`,
  `ProbabilityTheory.spiked_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur`,
  `ProbabilityTheory.spiked_sampleCovariance_hasLimitingSpectralDistributionInProb`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_hasLimitingSpectralDistributionInProb`,
  `ProbabilityTheory.spiked_sampleCovariance_tendsto_ae_supercritical`,
  `ProbabilityTheory.spiked_sampleCovariance_tendsto_ae_subcritical`,
  `ProbabilityTheory.spiked_sampleCovariance_tendsto_ae_bulk`,
  `ProbabilityTheory.spiked_sampleCovariance_tendstoInMeasure_supercritical`,
  `ProbabilityTheory.spiked_sampleCovariance_tendstoInMeasure_subcritical`,
  `ProbabilityTheory.spiked_sampleCovariance_tendstoInMeasure_bulk`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_tendsto_ae_supercritical`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_tendsto_ae_subcritical`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_tendsto_ae_unified`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_tendsto_ae_bulk`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_tendstoInMeasure_supercritical`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_tendstoInMeasure_subcritical`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_tendstoInMeasure_unified`,
  `ProbabilityTheory.isotropicSpiked_sampleCovariance_tendstoInMeasure_bulk`,
  `ProbabilityTheory.rademacher_canonicalSpiked_tendsto_ae_spectralMeasure`,
  `ProbabilityTheory.rademacher_canonicalSpiked_tendsto_ae_topEigenvalue`,
  `ProbabilityTheory.rademacher_canonicalSpiked_tendsto_ae_secondEigenvalue`.
- `ProbabilityTheory.isSpikedPopulation_zero_dirac_zero`,
  `ProbabilityTheory.anisotropic_sampleCovariance_zero_tendsto_ae_baseCase`,
  `ProbabilityTheory.spiked_sampleCovariance_zero_bbp_baseCase`,
  `ProbabilityTheory.isSpikedPopulation_rankOne_dirac_zero`,
  `ProbabilityTheory.anisotropic_sampleCovariance_rankOne_tendsto_ae_baseCase`,
  `ProbabilityTheory.spiked_sampleCovariance_rankOne_bbp_baseCase`,
  `ProbabilityTheory.correlatedRademacherArray`,
  `ProbabilityTheory.correlatedRademacherMatrix`,
  `ProbabilityTheory.sharpness_anisotropic_sampleCovariance_not_indep`,
  `ProbabilityTheory.sharpness_spiked_sampleCovariance_not_indep`,
  `ProbabilityTheory.sharpness_spiked_sampleCovariance_outlier_in_bulk`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Under standard Lean axioms, population covariance predicates and diagonal witnesses -/

section PopulationPredicates

/-- A sequence of `p k × p k` real population covariance matrices `A` is anisotropic with limiting
spectral law `H` if `H` is a compactly supported nonnegative probability measure, `‖A k‖` (in the
Euclidean `L2Operator` norm) is eventually uniformly bounded, each `A k` is positive semidefinite,
and the empirical spectral measures of `A k` converge weakly to `H`. -/
def IsAnisotropicPopulation {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) (H : Measure ℝ) : Prop :=
  ∃ hH : IsCompactNonnegProbMeasure H,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ‖A k‖ ≤ C) ∧
    ∃ hpsd : ∀ k, (A k).PosSemidef,
      Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
        atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩)

/-- Unfolding characterization of `IsAnisotropicPopulation`. -/
@[simp, grind =]
theorem isAnisotropicPopulation_iff {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) (H : Measure ℝ) :
    IsAnisotropicPopulation A H ↔
      ∃ hH : IsCompactNonnegProbMeasure H,
        (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ‖A k‖ ≤ C) ∧
        ∃ hpsd : ∀ k, (A k).PosSemidef,
          Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
            atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩) := by rfl

section AnisotropicProjections

variable {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
  {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}

/-- The limiting spectral law of an anisotropic population is compactly supported on `[0, ∞)`. -/
theorem IsAnisotropicPopulation.isCompactNonnegProbMeasure
    (hA : IsAnisotropicPopulation A H) : IsCompactNonnegProbMeasure H := hA.1

/-- An anisotropic population covariance sequence has eventually bounded Euclidean operator norm. -/
theorem IsAnisotropicPopulation.exists_l2_opNorm_le
    (hA : IsAnisotropicPopulation A H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ‖A k‖ ≤ C := hA.2.1

/-- Every matrix in an anisotropic population is positive semidefinite with empirical spectral
measure converging weakly to `H`. -/
theorem IsAnisotropicPopulation.exists_posSemidef_tendsto_spectralMeasure
    (hA : IsAnisotropicPopulation A H) :
    ∃ hpsd : ∀ k, (A k).PosSemidef,
      Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
        atTop (𝓝 ⟨H, hA.isCompactNonnegProbMeasure.isProbabilityMeasure⟩) := hA.2.2

end AnisotropicProjections

/-- A sequence of `p k × p k` real population covariance matrices `A` is a generalized spiked
population with `r` fixed antitone spikes `α : Fin r → ℝ` above `upperSupportEdge H` and bulk
limiting law `H` if `H` is compactly supported on `[0, ∞)`, each `A k` is positive semidefinite
with empirical spectral measure converging weakly to `H`, eventually `r < p k` with the top `r`
eigenvalues equal to `α`, and `λ_r(A k) → upperSupportEdge H`. -/
def IsSpikedPopulation {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) {r : ℕ} (α : Fin r → ℝ) (H : Measure ℝ) : Prop :=
  ∃ hH : IsCompactNonnegProbMeasure H,
    Antitone α ∧
    (∀ i : Fin r, upperSupportEdge H < α i) ∧
    ∃ hpsd : ∀ k, (A k).PosSemidef,
      Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
        atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩) ∧
      (∀ᶠ k : ℕ in atTop,
        r < p k ∧ ∀ i : Fin r, (hpsd k).isHermitian.nthEigenvalue i.val = α i) ∧
      Tendsto (fun k ↦ (hpsd k).isHermitian.nthEigenvalue r) atTop (𝓝 (upperSupportEdge H))

/-- Unfolding characterization of `IsSpikedPopulation`. -/
@[simp, grind =]
theorem isSpikedPopulation_iff {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) {r : ℕ} (α : Fin r → ℝ) (H : Measure ℝ) :
    IsSpikedPopulation A α H ↔
      ∃ hH : IsCompactNonnegProbMeasure H,
        Antitone α ∧
        (∀ i : Fin r, upperSupportEdge H < α i) ∧
        ∃ hpsd : ∀ k, (A k).PosSemidef,
          Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
            atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩) ∧
          (∀ᶠ k : ℕ in atTop,
            r < p k ∧ ∀ i : Fin r, (hpsd k).isHermitian.nthEigenvalue i.val = α i) ∧
          Tendsto (fun k ↦ (hpsd k).isHermitian.nthEigenvalue r)
            atTop (𝓝 (upperSupportEdge H)) := by rfl

section SpikedProjections

variable {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
  {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {r : ℕ} {α : Fin r → ℝ} {H : Measure ℝ}

/-- The bulk limiting distribution of a spiked population is compactly supported on `[0, ∞)`. -/
theorem IsSpikedPopulation.isCompactNonnegProbMeasure
    (hA : IsSpikedPopulation A α H) : IsCompactNonnegProbMeasure H := hA.1

/-- The fixed spike eigenvalues of a spiked population are nonincreasing. -/
theorem IsSpikedPopulation.antitone_spike (hA : IsSpikedPopulation A α H) : Antitone α := hA.2.1

/-- Every fixed spike eigenvalue lies strictly above `upperSupportEdge H`. -/
theorem IsSpikedPopulation.upperSupportEdge_lt_spike
    (hA : IsSpikedPopulation A α H) (i : Fin r) : upperSupportEdge H < α i := hA.2.2.1 i

/-- Unpacks the positive-semidefiniteness, spectral convergence, spike alignment, and no-outlier
bulk-edge convergence of a spiked population. -/
theorem IsSpikedPopulation.exists_posSemidef_spiked (hA : IsSpikedPopulation A α H) :
    ∃ hpsd : ∀ k, (A k).PosSemidef,
      Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
        atTop (𝓝 ⟨H, hA.isCompactNonnegProbMeasure.isProbabilityMeasure⟩) ∧
      (∀ᶠ k : ℕ in atTop,
        r < p k ∧ ∀ i : Fin r, (hpsd k).isHermitian.nthEigenvalue i.val = α i) ∧
      Tendsto (fun k ↦ (hpsd k).isHermitian.nthEigenvalue r)
        atTop (𝓝 (upperSupportEdge H)) := hA.2.2.2

/-- Every generalized spiked population is an anisotropic population with the same bulk law `H`. -/
theorem IsSpikedPopulation.isAnisotropicPopulation
    (hA : IsSpikedPopulation A α H) : IsAnisotropicPopulation A H := by
  obtain ⟨hH, _, hα_gt, hpsd, hspec, htop, hbulk⟩ := hA
  refine ⟨hH, ?_, hpsd, hspec⟩
  by_cases hr : 0 < r
  · refine ⟨α ⟨0, hr⟩, hH.upperSupportEdge_nonneg.trans (hα_gt ⟨0, hr⟩).le, ?_⟩
    filter_upwards [htop] with k ⟨_, hsp⟩
    exact (hpsd k).l2_opNorm_le_of_nthEigenvalue_zero_le (hsp ⟨0, hr⟩).le
  · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
    refine ⟨upperSupportEdge H + 1, by linarith [hH.upperSupportEdge_nonneg], ?_⟩
    filter_upwards [hbulk.eventually (Iic_mem_nhds (lt_add_one (upperSupportEdge H)))] with k hk
    rw [hr0] at hk
    exact (hpsd k).l2_opNorm_le_of_nthEigenvalue_zero_le hk

end SpikedProjections

/-- A sequence of `p k × p k` real population covariance matrices `A` is an isotropic spiked
population with bulk variance `σSq > 0` and spikes `α : Fin r → ℝ` if it is a spiked population
with bulk law `Measure.dirac σSq` and eventually all bulk eigenvalues `λ_j(A k)` (`r ≤ j < p k`)
equal `σSq`. -/
def IsIsotropicSpikedPopulation {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) (σSq : ℝ) {r : ℕ} (α : Fin r → ℝ) : Prop :=
  0 < σSq ∧
    IsSpikedPopulation A α (Measure.dirac σSq) ∧
    ∃ hpsd : ∀ k, (A k).PosSemidef,
      ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, r ≤ j → j < p k → (hpsd k).isHermitian.nthEigenvalue j = σSq

/-- Unfolding characterization of `IsIsotropicSpikedPopulation`. -/
@[simp, grind =]
theorem isIsotropicSpikedPopulation_iff {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) (σSq : ℝ) {r : ℕ} (α : Fin r → ℝ) :
    IsIsotropicSpikedPopulation A σSq α ↔
      0 < σSq ∧
        IsSpikedPopulation A α (Measure.dirac σSq) ∧
        ∃ hpsd : ∀ k, (A k).PosSemidef,
          ∀ᶠ k : ℕ in atTop,
            ∀ j : ℕ, r ≤ j → j < p k → (hpsd k).isHermitian.nthEigenvalue j = σSq := by rfl

section IsotropicProjections

variable {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
  {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {σSq : ℝ} {r : ℕ} {α : Fin r → ℝ}

/-- The bulk variance parameter `σSq` of an isotropic spiked population is positive. -/
theorem IsIsotropicSpikedPopulation.sigmaSq_pos
    (hA : IsIsotropicSpikedPopulation A σSq α) : 0 < σSq := hA.1

/-- Every isotropic spiked population is a generalized spiked population with bulk law
`Measure.dirac σSq`. -/
theorem IsIsotropicSpikedPopulation.isSpikedPopulation
    (hA : IsIsotropicSpikedPopulation A σSq α) :
    IsSpikedPopulation A α (Measure.dirac σSq) := hA.2.1

/-- Every isotropic spiked population is an anisotropic population with limiting law
`Measure.dirac σSq`. -/
theorem IsIsotropicSpikedPopulation.isAnisotropicPopulation
    (hA : IsIsotropicSpikedPopulation A σSq α) :
    IsAnisotropicPopulation A (Measure.dirac σSq) := hA.isSpikedPopulation.isAnisotropicPopulation

/-- Unpacks the eventual constant bulk spectrum `λ_j(A k) = σSq` (`r ≤ j < p k`). -/
theorem IsIsotropicSpikedPopulation.exists_posSemidef_bulk
    (hA : IsIsotropicSpikedPopulation A σSq α) :
    ∃ hpsd : ∀ k, (A k).PosSemidef,
      ∀ᶠ k : ℕ in atTop,
        ∀ j : ℕ, r ≤ j → j < p k → (hpsd k).isHermitian.nthEigenvalue j = σSq := hA.2.2

end IsotropicProjections

/-! #### Under standard Lean axioms, diagonal spectral helpers and canonical witnesses -/

private theorem cfc_sqrt_diagonal_of_nonneg {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  rw [CFC.sqrt_eq_iff (Matrix.diagonal d) (Matrix.diagonal fun i ↦ Real.sqrt (d i))
    (Matrix.posSemidef_diagonal_iff.mpr hd).nonneg
    (Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ Real.sqrt_nonneg _).nonneg,
    Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hd i))

private theorem nthEigenvalue_diagonal_of_antitone {m : ℕ} {d : Fin m → ℝ}
    (hd : Antitone d) (hH : (Matrix.diagonal d).IsHermitian) {j : ℕ} (hj : j < m) :
    hH.nthEigenvalue j = d ⟨j, hj⟩ := by
  have hroots : (Matrix.diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hsort : List.ofFn hH.eigenvalues₀ = List.ofFn d := by
    rw [← hH.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [RCLike.re_to_real, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hd.sortedGE_ofFn
  have hj' : j < Fintype.card (Fin m) := by simpa using hj
  rw [hH.nthEigenvalue_of_lt hj']
  simpa [hj, hj'] using congrArg (fun l : List ℝ ↦ l[j]?) hsort

private theorem spectralMeasure_diagonal_const {m : ℕ} [Nonempty (Fin m)] (c : ℝ)
    (hH : (Matrix.diagonal (fun _ : Fin m ↦ c)).IsHermitian) :
    (Matrix.diagonal (fun _ : Fin m ↦ c)).spectralMeasure hH =
      ⟨Measure.dirac c, inferInstance⟩ := by
  have heig₀ : ∀ j : Fin (Fintype.card (Fin m)), hH.eigenvalues₀ j = c := fun j ↦ by
    have h := nthEigenvalue_diagonal_of_antitone (d := fun _ : Fin m ↦ c)
      (fun _ _ _ ↦ le_rfl) hH (by simpa using j.isLt)
    rwa [hH.nthEigenvalue_of_lt j.isLt] at h
  have heig : ∀ i : Fin m, hH.eigenvalues i = c := fun i ↦ heig₀ _
  ext s hs
  simp only [ProbabilityMeasure.coe_mk]
  rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
  simp only [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : ((m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_fin m ▸ (Fintype.card_pos (α := Fin m)).ne')
  rw [← mul_assoc, ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m), one_mul]

private theorem rank_diagonal_single_le_one {m : ℕ} (a : ℝ) :
    (Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then a else 0)).rank ≤ 1 := by
  have hvec : Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then a else 0) =
      Matrix.vecMulVec (fun i : Fin m ↦ if i.val = 0 then a else 0)
        (fun i : Fin m ↦ if i.val = 0 then (1 : ℝ) else 0) := by
    ext i j
    rw [Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      simp [hij, hj]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hij, hj]
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [hij, hi]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij, hi]
  rw [hvec]
  exact Matrix.rank_vecMulVec_le _ _

private theorem tendsto_spectralMeasure_diagonal_rankOne (α₀ σ : ℝ) :
    Tendsto
      (fun k : ℕ ↦
        (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else σ)).spectralMeasure
          (Matrix.isHermitian_diagonal _))
      atTop (𝓝 ⟨Measure.dirac σ, inferInstance⟩) := by
  have hconst : Tendsto
      (fun k : ℕ ↦
        (Matrix.diagonal (fun _ : Fin (k + 2) ↦ σ)).spectralMeasure
          (Matrix.isHermitian_diagonal _))
      atTop (𝓝 ⟨Measure.dirac σ, inferInstance⟩) := by
    simp_rw [spectralMeasure_diagonal_const]; exact tendsto_const_nhds
  refine (Matrix.tendsto_spectralMeasure_iff_of_rank_sub_div_card_tendsto_zero
    (fun k ↦ Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else σ))
    (fun k ↦ Matrix.diagonal (fun _ : Fin (k + 2) ↦ σ))
    (fun _ ↦ Matrix.isHermitian_diagonal _) (fun _ ↦ Matrix.isHermitian_diagonal _) ?_).mpr hconst
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2))
  have hsub :
      Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else σ) -
        Matrix.diagonal (fun _ : Fin (k + 2) ↦ σ) =
      Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ - σ else 0) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.val = 0 <;> simp [hi]
    · simp [hij]
  rw [hsub, Fintype.card_fin]
  have hle : ((Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ - σ else 0)).rank : ℝ) ≤
      1 := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (rank_diagonal_single_le_one (m := k + 2) (α₀ - σ))
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- Canonical rank-one spiked diagonal spectrum `(4, 1, …, 1) ∈ ℝ^{k + 2}`. -/
def canonicalSpikedDiagVec (k : ℕ) : Fin (k + 2) → ℝ :=
  fun i ↦ if i.val = 0 then 4 else 1

/-- Definitional expansion of `canonicalSpikedDiagVec`. -/
theorem canonicalSpikedDiagVec_def (k : ℕ) :
    canonicalSpikedDiagVec k = fun i : Fin (k + 2) ↦ if i.val = 0 then 4 else 1 := by rfl

/-- Coordinatewise evaluation of `canonicalSpikedDiagVec`. -/
@[simp, grind =]
theorem canonicalSpikedDiagVec_apply (k : ℕ) (i : Fin (k + 2)) :
    canonicalSpikedDiagVec k i = if i.val = 0 then 4 else 1 := by rfl

private theorem antitone_canonicalSpikedDiagVec (k : ℕ) : Antitone (canonicalSpikedDiagVec k) := by
  intro a b hab
  simp only [canonicalSpikedDiagVec_apply]
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · simp [ha, hb]
  · simp [ha, hb]
  · omega
  · simp [ha, hb]

/-- Positive witness: `Matrix.diagonal (canonicalSpikedDiagVec k)` is an isotropic spiked
population with bulk variance `1` and single spike `4`. -/
theorem isIsotropicSpikedPopulation_canonicalSpikedDiag :
    IsIsotropicSpikedPopulation
      (fun k ↦ Matrix.diagonal (canonicalSpikedDiagVec k)) 1 (fun _ : Fin 1 ↦ (4 : ℝ)) := by
  have hpsd : ∀ k, (Matrix.diagonal (canonicalSpikedDiagVec k)).PosSemidef := fun k ↦
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      simp only [canonicalSpikedDiagVec_apply]; split_ifs <;> norm_num
  refine ⟨zero_lt_one, ⟨isCompactNonnegProbMeasure_dirac_one, fun _ _ _ ↦ le_rfl,
    fun _ ↦ by simp, hpsd, tendsto_spectralMeasure_diagonal_rankOne 4 1,
    Eventually.of_forall fun k ↦ ⟨by dsimp; omega, fun i ↦ ?_⟩, ?_⟩,
    hpsd, Eventually.of_forall fun k j hj hjp ↦ ?_⟩
  · rw [nthEigenvalue_diagonal_of_antitone (antitone_canonicalSpikedDiagVec k) _ (by omega)]
    simp
  · simp only [upperSupportEdge_dirac]
    have hval : ∀ k, (hpsd k).isHermitian.nthEigenvalue 1 = 1 := fun k ↦ by
      rw [nthEigenvalue_diagonal_of_antitone (antitone_canonicalSpikedDiagVec k) _ (by omega)]
      simp
    simp_rw [hval]; exact tendsto_const_nhds
  · rw [nthEigenvalue_diagonal_of_antitone (antitone_canonicalSpikedDiagVec k) _ hjp]
    simp [show j ≠ 0 by omega]

/-- Positive witness: `Matrix.diagonal (canonicalSpikedDiagVec k)` is a generalized spiked
population with spike `4` and bulk law `Measure.dirac 1`. -/
theorem isSpikedPopulation_canonicalSpikedDiag :
    IsSpikedPopulation
      (fun k ↦ Matrix.diagonal (canonicalSpikedDiagVec k))
      (fun _ : Fin 1 ↦ (4 : ℝ)) (Measure.dirac 1) :=
  isIsotropicSpikedPopulation_canonicalSpikedDiag.isSpikedPopulation

/-- Positive witness: `Matrix.diagonal (canonicalSpikedDiagVec k)` is an anisotropic population
with limiting law `Measure.dirac 1`. -/
theorem isAnisotropicPopulation_canonicalSpikedDiag :
    IsAnisotropicPopulation
      (fun k ↦ Matrix.diagonal (canonicalSpikedDiagVec k)) (Measure.dirac 1) :=
  isIsotropicSpikedPopulation_canonicalSpikedDiag.isAnisotropicPopulation

/-- Negative witness: the zero measure is never the limiting spectral law of an anisotropic
population. -/
theorem not_isAnisotropicPopulation_zero_measure {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) : ¬ IsAnisotropicPopulation A 0 :=
  fun h ↦ not_isCompactNonnegProbMeasure_zero h.isCompactNonnegProbMeasure

/-- Negative witness: a zero spike `α = 0` cannot satisfy `IsSpikedPopulation` above
`Measure.dirac 1`. -/
theorem not_isSpikedPopulation_zero_spike {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) :
    ¬ IsSpikedPopulation A (fun _ : Fin 1 ↦ (0 : ℝ)) (Measure.dirac 1) := by
  intro h; have hlt := h.upperSupportEdge_lt_spike 0; simp at hlt; linarith

/-- Negative witness: zero bulk variance `σSq = 0` never satisfies `IsIsotropicSpikedPopulation`. -/
theorem not_isIsotropicSpikedPopulation_zero_sigmaSq {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) {r : ℕ} (α : Fin r → ℝ) :
    ¬ IsIsotropicSpikedPopulation A 0 α :=
  fun h ↦ lt_irrefl 0 h.sigmaSq_pos

private theorem aestronglyMeasurable_nthEigenvalue_anisotropicSampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p n : ℕ} {M₄ : ℝ}
    (A : Matrix (Fin p) (Fin p) ℝ) {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (j : ℕ) :
    AEStronglyMeasurable
      (fun ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance A (Z ω)).nthEigenvalue j) P :=
  Matrix.aestronglyMeasurable_nthEigenvalue
    (fun ω ↦ Matrix.isHermitian_anisotropicSampleCovariance A (Z ω))
    (fun a b ↦ Matrix.aestronglyMeasurable_anisotropicSampleCovariance_entry A
      (fun i m ↦ (hZ.integrable_entry i m).aestronglyMeasurable) a b) j

end PopulationPredicates

/-! ### Canonical proved megatheorems -/

section Megatheorems

/-- **Anisotropic Marchenko–Pastur Bulk Law** (Marchenko–Pastur, 1967; Silverstein, 1995,
Theorem 1.1; Bai–Silverstein, 2010, Theorem 4.3): under a Marchenko–Pastur aspect-ratio schedule
`p k / n k → c > 0` satisfying Borel–Cantelli summability `∑_k (n k)⁻² < ∞`, a uniformly bounded
anisotropic population covariance sequence `A k` with empirical spectral distribution converging
weakly to `H`, and standardized fourth-moment arrays `Z k` with uniform bound `M₄ > 0`, the
empirical spectral measure of `anisotropicSampleCovariance (A k) (Z k ω)` converges weakly almost
surely to `generalizedMarchenkoPasturMeasure c H`. -/
theorem anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hA : IsAnisotropicPopulation A H)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)))
      atTop
      (𝓝 ⟨generalizedMarchenkoPasturMeasure c H,
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          hS.aspectRatio_pos hA.isCompactNonnegProbMeasure).isProbabilityMeasure⟩) := by
  obtain ⟨hH, ⟨C, hC, hAnorm⟩, hpsd, hspec⟩ := hA
  exact anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur_of_posSemidef
    hS hsum hM₄ hH hC hAnorm hpsd hspec hZ

/-- **Generalized BBP Eigenvalue Phase Transition** (Baik–Silverstein, 2006, Theorem 1.1;
Bai–Yao, 2008, 2012, Theorem 3.1; Yao–Zheng–Bai, 2015, Theorem 11.3): under a Marchenko–Pastur
schedule `p k / n k → c > 0` with strictly increasing sample sizes `StrictMono n`, a generalized
spiked population covariance sequence `A k` with fixed spikes `α : Fin r → ℝ` above
`upperSupportEdge H` and no-outlier bulk edge `λ_r(A k) → upperSupportEdge H`, and nested top-left
submatrices `nestedMatrixSlice X (p k) (n k)` of a single standardized fourth-moment i.i.d. array
`X : Ω → ℕ × ℕ → ℝ` with bound `M₄ > 0`, the extreme sample eigenvalues of
`anisotropicSampleCovariance (A k) (nestedMatrixSlice X (p k) (n k) ω)` satisfy almost surely:
1. every supercritical spike `α i > silversteinSpikeThreshold c H` detaches to
   `silversteinPsi c H (α i)`;
2. every subcritical or critical spike `α i ≤ silversteinSpikeThreshold c H` sticks to
   `generalizedMPBulkEdge c H`;
3. the top non-spiked sample eigenvalue `λ_r(S_k)` converges to `generalizedMPBulkEdge c H`. -/
theorem spiked_sampleCovariance_bbp_phaseTransition_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {r : ℕ} {α : Fin r → ℝ} {H : Measure ℝ}
    (hA : IsSpikedPopulation A α H)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    (∀ i : Fin r, silversteinSpikeThreshold c H < α i →
      ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
          (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
        atTop (𝓝 (silversteinPsi c H (α i)))) ∧
    (∀ i : Fin r, α i ≤ silversteinSpikeThreshold c H →
      ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
          (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
        atTop (𝓝 (generalizedMPBulkEdge c H))) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue r)
      atTop (𝓝 (generalizedMPBulkEdge c H))) := by
  rcases hA with ⟨hH, hα_anti, hα_gt, hA_psd, hA_spec, hA_top, hA_bulk⟩
  exact spiked_sampleCovariance_bbp_phaseTransition_ae_proof
    hS hn_mono hM₄ hH hα_anti hα_gt hA_psd hA_spec hA_top hA_bulk hX

end Megatheorems

/-! ### Standard megatheorem corollaries -/

section Corollaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
  {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}

section BulkCorollaries

variable {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
  {H : Measure ℝ} {r : ℕ} {α : Fin r → ℝ} {σSq : ℝ}

/-- Almost-sure pointwise CDF convergence of anisotropic sample covariance matrices at every
continuity point `x` of `generalizedMarchenkoPasturMeasure c H`. -/
theorem anisotropic_sampleCovariance_tendsto_ae_cdf
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) (hA : IsAnisotropicPopulation A H)
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    {x : ℝ} (hx : generalizedMarchenkoPasturMeasure c H {x} = 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ cdf ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) x)
      atTop (𝓝 (cdf (generalizedMarchenkoPasturMeasure c H) x)) := by
  have := (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
    hS.aspectRatio_pos hA.isCompactNonnegProbMeasure).isProbabilityMeasure
  filter_upwards [anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    hS hsum hM₄ hA hZ] with ω hω
  exact ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hω
    ((Measure.continuousAt_cdf_iff (generalizedMarchenkoPasturMeasure c H) x).2 hx)

/-- In-probability limiting spectral distribution convergence of anisotropic sample covariance
matrices to `generalizedMarchenkoPasturMeasure c H`. -/
theorem anisotropic_sampleCovariance_hasLimitingSpectralDistributionInProb
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) (hA : IsAnisotropicPopulation A H)
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω))
      (generalizedMarchenkoPasturMeasure c H) :=
  hasLimitingSpectralDistributionInProb_of_tendsto_ae
    (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω))
    (fun k i j ↦ Matrix.aestronglyMeasurable_anisotropicSampleCovariance_entry (A k)
      (fun a m ↦ ((hZ k).integrable_entry a m).aestronglyMeasurable) i j)
    (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
      hS.aspectRatio_pos hA.isCompactNonnegProbMeasure).isProbabilityMeasure
    (fun _ hx ↦ anisotropic_sampleCovariance_tendsto_ae_cdf hS hsum hM₄ hA hZ hx)

/-- Almost-sure global empirical spectral distribution convergence for generalized spiked
populations to `generalizedMarchenkoPasturMeasure c H`. -/
theorem spiked_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) (hA : IsSpikedPopulation A α H)
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)))
      atTop
      (𝓝 ⟨generalizedMarchenkoPasturMeasure c H,
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          hS.aspectRatio_pos hA.isCompactNonnegProbMeasure).isProbabilityMeasure⟩) :=
  anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    hS hsum hM₄ hA.isAnisotropicPopulation hZ

/-- In-probability global empirical spectral distribution convergence for generalized spiked
populations to `generalizedMarchenkoPasturMeasure c H`. -/
theorem spiked_sampleCovariance_hasLimitingSpectralDistributionInProb
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) (hA : IsSpikedPopulation A α H)
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω))
      (generalizedMarchenkoPasturMeasure c H) :=
  anisotropic_sampleCovariance_hasLimitingSpectralDistributionInProb
    hS hsum hM₄ hA.isAnisotropicPopulation hZ

/-- Almost-sure global empirical spectral distribution convergence for isotropic spiked populations
to `generalizedMarchenkoPasturMeasure c (Measure.dirac σSq)`. -/
theorem isotropicSpiked_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) (hA : IsIsotropicSpikedPopulation A σSq α)
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)))
      atTop
      (𝓝 ⟨generalizedMarchenkoPasturMeasure c (Measure.dirac σSq),
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          hS.aspectRatio_pos
          hA.isSpikedPopulation.isCompactNonnegProbMeasure).isProbabilityMeasure⟩) :=
  spiked_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    hS hsum hM₄ hA.isSpikedPopulation hZ

/-- In-probability global empirical spectral distribution convergence for isotropic spiked
populations to `generalizedMarchenkoPasturMeasure c (Measure.dirac σSq)`. -/
theorem isotropicSpiked_sampleCovariance_hasLimitingSpectralDistributionInProb
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) (hA : IsIsotropicSpikedPopulation A σSq α)
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω))
      (generalizedMarchenkoPasturMeasure c (Measure.dirac σSq)) :=
  spiked_sampleCovariance_hasLimitingSpectralDistributionInProb
    hS hsum hM₄ hA.isSpikedPopulation hZ

end BulkCorollaries

section SpikedOutlierCorollaries

variable {X : Ω → ℕ × ℕ → ℝ} {r : ℕ} {α : Fin r → ℝ} {H : Measure ℝ}

/-- Almost-sure convergence `λ_i(S_k) → silversteinPsi c H (α i)` for supercritical spikes under a
nested standardized fourth-moment i.i.d. array. -/
theorem spiked_sampleCovariance_tendsto_ae_supercritical
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsSpikedPopulation A α H) (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (i : Fin r) (hi : silversteinSpikeThreshold c H < α i) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (𝓝 (silversteinPsi c H (α i))) :=
  (spiked_sampleCovariance_bbp_phaseTransition_ae hS hn_mono hM₄ hA hX).1 i hi

/-- Almost-sure bulk sticking `λ_i(S_k) → generalizedMPBulkEdge c H` for subcritical/critical
spikes under a nested standardized fourth-moment i.i.d. array. -/
theorem spiked_sampleCovariance_tendsto_ae_subcritical
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsSpikedPopulation A α H) (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (i : Fin r) (hi : α i ≤ silversteinSpikeThreshold c H) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (𝓝 (generalizedMPBulkEdge c H)) :=
  (spiked_sampleCovariance_bbp_phaseTransition_ae hS hn_mono hM₄ hA hX).2.1 i hi

/-- Almost-sure convergence `λ_r(S_k) → generalizedMPBulkEdge c H` of the top non-spiked sample
eigenvalue under a nested standardized fourth-moment i.i.d. array. -/
theorem spiked_sampleCovariance_tendsto_ae_bulk
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsSpikedPopulation A α H) (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue r)
      atTop (𝓝 (generalizedMPBulkEdge c H)) :=
  (spiked_sampleCovariance_bbp_phaseTransition_ae hS hn_mono hM₄ hA hX).2.2

/-- In-probability convergence of a supercritical sample eigenvalue to
`silversteinPsi c H (α i)`. -/
theorem spiked_sampleCovariance_tendstoInMeasure_supercritical
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsSpikedPopulation A α H) (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (i : Fin r) (hi : silversteinSpikeThreshold c H < α i) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (fun _ ↦ silversteinPsi c H (α i)) :=
  tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_nthEigenvalue_anisotropicSampleCovariance (A k)
      (hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (p k) (n k)) i.val)
    (spiked_sampleCovariance_tendsto_ae_supercritical hS hn_mono hM₄ hA hX i hi)

/-- In-probability bulk sticking of a subcritical or critical sample eigenvalue to
`generalizedMPBulkEdge c H`. -/
theorem spiked_sampleCovariance_tendstoInMeasure_subcritical
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsSpikedPopulation A α H) (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (i : Fin r) (hi : α i ≤ silversteinSpikeThreshold c H) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (fun _ ↦ generalizedMPBulkEdge c H) :=
  tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_nthEigenvalue_anisotropicSampleCovariance (A k)
      (hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (p k) (n k)) i.val)
    (spiked_sampleCovariance_tendsto_ae_subcritical hS hn_mono hM₄ hA hX i hi)

/-- In-probability convergence of the top non-spiked sample eigenvalue `λ_r(S_k)` to
`generalizedMPBulkEdge c H`. -/
theorem spiked_sampleCovariance_tendstoInMeasure_bulk
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsSpikedPopulation A α H) (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue r)
      atTop (fun _ ↦ generalizedMPBulkEdge c H) :=
  tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_nthEigenvalue_anisotropicSampleCovariance (A k)
      (hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (p k) (n k)) r)
    (spiked_sampleCovariance_tendsto_ae_bulk hS hn_mono hM₄ hA hX)

end SpikedOutlierCorollaries

section IsotropicOutlierCorollaries

variable {X : Ω → ℕ × ℕ → ℝ} {σSq : ℝ} {r : ℕ} {α : Fin r → ℝ}

/-- Isotropic Baik–Silverstein supercritical sample eigenvalue limit (almost sure). -/
theorem isotropicSpiked_sampleCovariance_tendsto_ae_supercritical
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsIsotropicSpikedPopulation A σSq α)
    (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (i : Fin r) (hi : σSq * (1 + Real.sqrt c) < α i) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (𝓝 (α i * (1 + c * σSq / (α i - σSq)))) := by
  rw [← silversteinPsi_dirac c σSq (α i)]
  refine spiked_sampleCovariance_tendsto_ae_supercritical
    hS hn_mono hM₄ hA.isSpikedPopulation hX i ?_
  rwa [silversteinSpikeThreshold_dirac hS.aspectRatio_pos.le hA.sigmaSq_pos.le]

/-- Isotropic Baik–Silverstein subcritical/critical sticking (almost sure). -/
theorem isotropicSpiked_sampleCovariance_tendsto_ae_subcritical
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsIsotropicSpikedPopulation A σSq α)
    (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (i : Fin r) (hi : α i ≤ σSq * (1 + Real.sqrt c)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (𝓝 (σSq * marchenkoPasturUpperEdge c)) := by
  rw [← generalizedMPBulkEdge_dirac hS.aspectRatio_pos.le hA.sigmaSq_pos.le]
  refine spiked_sampleCovariance_tendsto_ae_subcritical
    hS hn_mono hM₄ hA.isSpikedPopulation hX i ?_
  rwa [silversteinSpikeThreshold_dirac hS.aspectRatio_pos.le hA.sigmaSq_pos.le]

/-- Unified isotropic Baik–Silverstein sample eigenvalue limit (almost sure). -/
theorem isotropicSpiked_sampleCovariance_tendsto_ae_unified
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsIsotropicSpikedPopulation A σSq α)
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) (i : Fin r) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (𝓝 (isotropicSpikeSampleLimit c σSq (α i))) := by
  by_cases hi : σSq * (1 + Real.sqrt c) < α i
  · rw [isotropicSpikeSampleLimit_of_gt hi]
    exact isotropicSpiked_sampleCovariance_tendsto_ae_supercritical hS hn_mono hM₄ hA hX i hi
  · rw [isotropicSpikeSampleLimit_of_le (not_lt.mp hi)]
    exact isotropicSpiked_sampleCovariance_tendsto_ae_subcritical
      hS hn_mono hM₄ hA hX i (not_lt.mp hi)

/-- Isotropic Baik–Silverstein top non-spiked bulk eigenvalue limit (almost sure). -/
theorem isotropicSpiked_sampleCovariance_tendsto_ae_bulk
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsIsotropicSpikedPopulation A σSq α)
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue r)
      atTop (𝓝 (σSq * marchenkoPasturUpperEdge c)) := by
  rw [← generalizedMPBulkEdge_dirac hS.aspectRatio_pos.le hA.sigmaSq_pos.le]
  exact spiked_sampleCovariance_tendsto_ae_bulk hS hn_mono hM₄ hA.isSpikedPopulation hX

/-- Isotropic Baik–Silverstein supercritical sample eigenvalue limit (in probability). -/
theorem isotropicSpiked_sampleCovariance_tendstoInMeasure_supercritical
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsIsotropicSpikedPopulation A σSq α)
    (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (i : Fin r) (hi : σSq * (1 + Real.sqrt c) < α i) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (fun _ ↦ α i * (1 + c * σSq / (α i - σSq))) :=
  tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_nthEigenvalue_anisotropicSampleCovariance (A k)
      (hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (p k) (n k)) i.val)
    (isotropicSpiked_sampleCovariance_tendsto_ae_supercritical hS hn_mono hM₄ hA hX i hi)

/-- Isotropic Baik–Silverstein subcritical/critical sticking (in probability). -/
theorem isotropicSpiked_sampleCovariance_tendstoInMeasure_subcritical
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsIsotropicSpikedPopulation A σSq α)
    (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (i : Fin r) (hi : α i ≤ σSq * (1 + Real.sqrt c)) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (fun _ ↦ σSq * marchenkoPasturUpperEdge c) :=
  tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_nthEigenvalue_anisotropicSampleCovariance (A k)
      (hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (p k) (n k)) i.val)
    (isotropicSpiked_sampleCovariance_tendsto_ae_subcritical hS hn_mono hM₄ hA hX i hi)

/-- Unified isotropic Baik–Silverstein sample eigenvalue limit (in probability). -/
theorem isotropicSpiked_sampleCovariance_tendstoInMeasure_unified
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsIsotropicSpikedPopulation A σSq α)
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) (i : Fin r) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
      atTop (fun _ ↦ isotropicSpikeSampleLimit c σSq (α i)) :=
  tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_nthEigenvalue_anisotropicSampleCovariance (A k)
      (hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (p k) (n k)) i.val)
    (isotropicSpiked_sampleCovariance_tendsto_ae_unified hS hn_mono hM₄ hA hX i)

/-- Isotropic Baik–Silverstein top non-spiked bulk eigenvalue limit (in probability). -/
theorem isotropicSpiked_sampleCovariance_tendstoInMeasure_bulk
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    (hA : IsIsotropicSpikedPopulation A σSq α)
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue r)
      atTop (fun _ ↦ σSq * marchenkoPasturUpperEdge c) :=
  tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_nthEigenvalue_anisotropicSampleCovariance (A k)
      (hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (p k) (n k)) r)
    (isotropicSpiked_sampleCovariance_tendsto_ae_bulk hS hn_mono hM₄ hA hX)

end IsotropicOutlierCorollaries

end Corollaries

section CanonicalRademacherCorollaries

/-- Concrete nested Rademacher instantiation of the bulk law (`c = 1`, `σSq = 1`, `α₀ = 4`):
almost-sure weak convergence to `generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)`. -/
theorem rademacher_canonicalSpiked_tendsto_ae_spectralMeasure :
    ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
      (fun k ↦
        (Matrix.anisotropicSampleCovariance (Matrix.diagonal (canonicalSpikedDiagVec k))
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _))
      atTop
      (𝓝 ⟨generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1),
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          zero_lt_one isCompactNonnegProbMeasure_dirac_one).isProbabilityMeasure⟩) :=
  isotropicSpiked_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    isMarchenkoPasturSchedule_add_two summable_inv_sq_add_two zero_lt_one
    isIsotropicSpikedPopulation_canonicalSpikedDiag
    (fun k ↦ isStandardizedFourthMomentIIDArray_rademacherNestedArray
      |>.isStandardizedFourthMomentMatrix_nestedMatrixSlice (k + 2) (k + 2))

/-- Concrete nested Rademacher instantiation of the supercritical BBP outlier limit
(`λ_0(S_k) → 16 / 3` almost surely). -/
theorem rademacher_canonicalSpiked_tendsto_ae_topEigenvalue :
    ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
      (fun k ↦
        (Matrix.isHermitian_anisotropicSampleCovariance
          (Matrix.diagonal (canonicalSpikedDiagVec k))
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue 0)
      atTop (𝓝 (16 / 3 : ℝ)) := by
  have h := isotropicSpiked_sampleCovariance_tendsto_ae_unified
    isMarchenkoPasturSchedule_add_two (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 2) zero_lt_one
    isIsotropicSpikedPopulation_canonicalSpikedDiag
    isStandardizedFourthMomentIIDArray_rademacherNestedArray 0
  simpa only [isotropicSpikeSampleLimit_one_one_four, Fin.val_zero] using h

/-- Concrete nested Rademacher instantiation of the top bulk eigenvalue limit (`λ_1(S_k) → 4`
almost surely). -/
theorem rademacher_canonicalSpiked_tendsto_ae_secondEigenvalue :
    ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
      (fun k ↦
        (Matrix.isHermitian_anisotropicSampleCovariance
          (Matrix.diagonal (canonicalSpikedDiagVec k))
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue 1)
      atTop (𝓝 (4 : ℝ)) := by
  have h := isotropicSpiked_sampleCovariance_tendsto_ae_bulk
    isMarchenkoPasturSchedule_add_two (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 2) zero_lt_one
    isIsotropicSpikedPopulation_canonicalSpikedDiag
    isStandardizedFourthMomentIIDArray_rademacherNestedArray
  simpa only [one_mul, marchenkoPasturUpperEdge_def, Real.sqrt_one,
    show (1 + 1 : ℝ) ^ 2 = 4 by norm_num] using h

end CanonicalRademacherCorollaries

/-! ### Unmarked (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
counterexamples -/

section StandardAxiomsBaseCasesAndSharpness

/-! #### Base case 1: zero population covariance `A k = 0`, `H = Measure.dirac 0`, `r = 0` -/

/-- Under standard Lean axioms, witness: the zero covariance sequence `0 : Matrix (Fin (k + 2))
(Fin (k + 2)) ℝ` is a
spiked population with `r = 0` spikes and bulk law `Measure.dirac 0`. -/
theorem isSpikedPopulation_zero_dirac_zero :
    IsSpikedPopulation
      (fun k ↦ (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)) Fin.elim0 (Measure.dirac 0) := by
  refine ⟨isCompactNonnegProbMeasure_dirac le_rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun _ ↦ Matrix.PosSemidef.zero, ?_,
    Eventually.of_forall fun _ ↦ ⟨by dsimp; omega, fun i ↦ Fin.elim0 i⟩, ?_⟩
  · have hspec : ∀ k,
        (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ).spectralMeasure
          Matrix.PosSemidef.zero.isHermitian = ⟨Measure.dirac 0, inferInstance⟩ := fun k ↦
      (Matrix.spectralMeasure_eq_of_charpoly_eq _ (Matrix.isHermitian_diagonal _)
        (congrArg Matrix.charpoly (Matrix.diagonal_zero (n := Fin (k + 2)) (α := ℝ)).symm)).trans
        (spectralMeasure_diagonal_const 0 (Matrix.isHermitian_diagonal _))
    simp_rw [hspec]; exact tendsto_const_nhds
  · simp only [upperSupportEdge_dirac]
    have heig : ∀ k,
        (Matrix.PosSemidef.zero (n := Fin (k + 2)) (R := ℝ)).isHermitian.nthEigenvalue 0 = 0 :=
      fun k ↦
        (Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq _ (Matrix.isHermitian_diagonal _)
          (congrArg Matrix.charpoly (Matrix.diagonal_zero (n := Fin (k + 2)) (α := ℝ)).symm)
          0).trans (nthEigenvalue_diagonal_of_antitone (d := fun _ : Fin (k + 2) ↦ (0 : ℝ))
            (fun _ _ _ ↦ le_rfl) (Matrix.isHermitian_diagonal _) (j := 0) (by omega))
    simp_rw [heig]; exact tendsto_const_nhds

/-- Base case (under standard Lean axioms) for the anisotropic bulk law (`A k = 0`, `H =
Measure.dirac 0`, `c = 1`,
nested i.i.d. Rademacher arrays). -/
theorem anisotropic_sampleCovariance_zero_tendsto_ae_baseCase :
    ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
      (fun k ↦
        (Matrix.anisotropicSampleCovariance (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _))
      atTop
      (𝓝 ⟨generalizedMarchenkoPasturMeasure 1 (Measure.dirac 0),
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          zero_lt_one (isCompactNonnegProbMeasure_dirac le_rfl)).isProbabilityMeasure⟩) := by
  refine ae_of_all _ fun ω ↦ ?_
  have htarget :
      (⟨generalizedMarchenkoPasturMeasure 1 (Measure.dirac 0),
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          zero_lt_one (isCompactNonnegProbMeasure_dirac le_rfl)).isProbabilityMeasure⟩ :
        ProbabilityMeasure ℝ) = ⟨Measure.dirac 0, inferInstance⟩ := by
    ext s _; simp [generalizedMarchenkoPasturMeasure_dirac_zero zero_lt_one]
  rw [htarget]
  have hterm : ∀ k,
      (Matrix.anisotropicSampleCovariance (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
        (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance _ _) =
        ⟨Measure.dirac 0, inferInstance⟩ := fun k ↦
    (Matrix.spectralMeasure_eq_of_charpoly_eq _ (Matrix.isHermitian_diagonal _)
      (congrArg Matrix.charpoly <| (Matrix.anisotropicSampleCovariance_zero_left _).trans
        (Matrix.diagonal_zero (n := Fin (k + 2)) (α := ℝ)).symm)).trans
      (spectralMeasure_diagonal_const 0 (Matrix.isHermitian_diagonal _))
  simp_rw [hterm]; exact tendsto_const_nhds

/-- Base case (under standard Lean axioms) for the generalized BBP phase transition (`r = 0`, `A k =
0`,
`H = Measure.dirac 0`, `c = 1`, nested i.i.d. Rademacher arrays). -/
theorem spiked_sampleCovariance_zero_bbp_baseCase :
    (∀ i : Fin 0, silversteinSpikeThreshold 1 (Measure.dirac 0) < Fin.elim0 i →
      ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
        (fun k ↦
          (Matrix.isHermitian_anisotropicSampleCovariance
            (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
            (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue i.val)
        atTop (𝓝 (silversteinPsi 1 (Measure.dirac 0) (Fin.elim0 i)))) ∧
    (∀ i : Fin 0, Fin.elim0 i ≤ silversteinSpikeThreshold 1 (Measure.dirac 0) →
      ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
        (fun k ↦
          (Matrix.isHermitian_anisotropicSampleCovariance
            (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
            (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue i.val)
        atTop (𝓝 (generalizedMPBulkEdge 1 (Measure.dirac 0)))) ∧
    (∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
      (fun k ↦
        (Matrix.isHermitian_anisotropicSampleCovariance
          (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue 0)
      atTop (𝓝 (generalizedMPBulkEdge 1 (Measure.dirac 0)))) := by
  refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ae_of_all _ fun ω ↦ ?_⟩
  rw [generalizedMPBulkEdge_dirac_zero]
  have heig : ∀ k,
      (Matrix.isHermitian_anisotropicSampleCovariance
        (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
        (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue 0 = 0 := fun k ↦
    (Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq _ (Matrix.isHermitian_diagonal _)
      (congrArg Matrix.charpoly <| (Matrix.anisotropicSampleCovariance_zero_left _).trans
        (Matrix.diagonal_zero (n := Fin (k + 2)) (α := ℝ)).symm) 0).trans
      (nthEigenvalue_diagonal_of_antitone (d := fun _ : Fin (k + 2) ↦ (0 : ℝ))
        (fun _ _ _ ↦ le_rfl) (Matrix.isHermitian_diagonal _) (j := 0) (by omega))
  simp_rw [heig]; exact tendsto_const_nhds

/-! #### Base case 2: rank-one supercritical spike `A k = diag(α₀, 0, …, 0)` (`α₀ > 0`, `H = δ₀`) -/

private theorem antitone_rankOneDiag {α₀ : ℝ} (hα : 0 ≤ α₀) (k : ℕ) :
    Antitone (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0) := by
  intro a b hab
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · simp [ha, hb]
  · simp [ha, hb, hα]
  · omega
  · simp [ha, hb]

private theorem anisotropicSampleCovariance_rankOne_eq_self {α₀ : ℝ} (hα : 0 ≤ α₀) {k : ℕ}
    {Z : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ} (hZ0 : ∀ j : Fin (k + 2), (Z 0 j) ^ 2 = 1) :
    Matrix.anisotropicSampleCovariance
        (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0)) Z =
      Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0) := by
  let d : Fin (k + 2) → ℝ := fun i ↦ if i.val = 0 then α₀ else 0
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by dsimp only [d]; split_ifs <;> linarith
  rw [Matrix.anisotropicSampleCovariance_def, cfc_sqrt_diagonal_of_nonneg hd_nn]
  ext a b
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sampleCovariance_apply,
    Fintype.card_fin, smul_eq_mul, star_trivial, Matrix.diagonal_apply]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb
    have hsum : (∑ j : Fin (k + 2), Z 0 j * Z 0 j) = ((k + 2 : ℕ) : ℝ) := by
      have hsq : ∀ j : Fin (k + 2), Z 0 j * Z 0 j = 1 := fun j ↦ by rw [← sq]; exact hZ0 j
      simp [hsq]
    simp only [↓reduceIte, d, Fin.val_zero, hsum]
    have hk_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      Real.sqrt α₀ * (1 / ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * Real.sqrt α₀
          = Real.sqrt α₀ * Real.sqrt α₀ := by field_simp [hk_ne]
      _ = α₀ := Real.mul_self_sqrt hα
  · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    simp [hab, d, hb]
  · have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
    simp [hab, d, ha]
  · by_cases hab : a = b
    · subst hab; simp [d, ha]
    · simp [hab, d, ha]

private theorem ae_all_rademacherNested_rowZero_sq_eq_one :
    ∀ᵐ ω ∂rademacherArrayMeasure,
      ∀ k : ℕ, ∀ j : Fin (k + 2),
        (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω 0 j) ^ 2 = 1 := by
  rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j
  simpa only [nestedMatrixSlice_rademacherNestedArray] using
    ae_sq_rademacherMatrixSlice_eq_one 0 (k + 2) (k + 2) 0 j

private theorem nthEigenvalue_rankOne_sampleCovariance {α₀ : ℝ} (hα : 0 ≤ α₀) {k j : ℕ}
    (hj : j < k + 2) {Z : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ}
    (hZ0 : ∀ m : Fin (k + 2), (Z 0 m) ^ 2 = 1) :
    (Matrix.isHermitian_anisotropicSampleCovariance
      (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0)) Z).nthEigenvalue j =
      if j = 0 then α₀ else 0 := by
  have hdiag := nthEigenvalue_diagonal_of_antitone (antitone_rankOneDiag hα k)
    (Matrix.isHermitian_diagonal _) hj
  have hch := congrArg Matrix.charpoly (anisotropicSampleCovariance_rankOne_eq_self hα hZ0)
  exact (Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq _ (Matrix.isHermitian_diagonal _) hch
    j).trans hdiag

/-- Under standard Lean axioms, witness: for any `α₀ > 0`, `Matrix.diagonal (fun i ↦ if i.val = 0
then α₀ else 0)` is
a generalized spiked population with single spike `α₀` and bulk law `Measure.dirac 0`. -/
theorem isSpikedPopulation_rankOne_dirac_zero {α₀ : ℝ} (hα : 0 < α₀) :
    IsSpikedPopulation
      (fun k ↦ Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0))
      (fun _ : Fin 1 ↦ α₀) (Measure.dirac 0) := by
  have hpsd : ∀ k,
      (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0)).PosSemidef :=
    fun k ↦ Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by split_ifs <;> linarith
  refine ⟨isCompactNonnegProbMeasure_dirac le_rfl, fun _ _ _ ↦ le_rfl,
    fun _ ↦ by simpa using hα, hpsd, tendsto_spectralMeasure_diagonal_rankOne α₀ 0,
    Eventually.of_forall fun k ↦ ⟨by dsimp; omega, fun i ↦ ?_⟩, ?_⟩
  · rw [nthEigenvalue_diagonal_of_antitone (antitone_rankOneDiag hα.le k) _ (by omega)]
    simp
  · simp only [upperSupportEdge_dirac]
    have hval : ∀ k, (hpsd k).isHermitian.nthEigenvalue 1 = 0 := fun k ↦ by
      rw [nthEigenvalue_diagonal_of_antitone (antitone_rankOneDiag hα.le k) _ (by omega)]; simp
    simp_rw [hval]; exact tendsto_const_nhds

/-- Base case (under standard Lean axioms) for the anisotropic bulk law (rank-one supercritical
population `α₀ > 0`,
`H = Measure.dirac 0`, `c = 1`, nested i.i.d. Rademacher arrays). -/
theorem anisotropic_sampleCovariance_rankOne_tendsto_ae_baseCase {α₀ : ℝ} (hα : 0 < α₀) :
    ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
      (fun k ↦
        (Matrix.anisotropicSampleCovariance
          (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0))
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _))
      atTop
      (𝓝 ⟨generalizedMarchenkoPasturMeasure 1 (Measure.dirac 0),
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          zero_lt_one (isCompactNonnegProbMeasure_dirac le_rfl)).isProbabilityMeasure⟩) := by
  have htarget :
      (⟨generalizedMarchenkoPasturMeasure 1 (Measure.dirac 0),
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          zero_lt_one (isCompactNonnegProbMeasure_dirac le_rfl)).isProbabilityMeasure⟩ :
        ProbabilityMeasure ℝ) = ⟨Measure.dirac 0, inferInstance⟩ := by
    ext s _; simp [generalizedMarchenkoPasturMeasure_dirac_zero zero_lt_one]
  rw [htarget]
  filter_upwards [ae_all_rademacherNested_rowZero_sq_eq_one] with ω hω
  have heq : ∀ k,
      (Matrix.anisotropicSampleCovariance
        (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0))
        (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance _ _) =
      (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0)).spectralMeasure
        (Matrix.isHermitian_diagonal _) := fun k ↦
    Matrix.spectralMeasure_eq_of_charpoly_eq _ _
      (congrArg Matrix.charpoly (anisotropicSampleCovariance_rankOne_eq_self hα.le (hω k)))
  simp_rw [heq]; exact tendsto_spectralMeasure_diagonal_rankOne α₀ 0

/-- Base case (under standard Lean axioms) for the generalized BBP phase transition (nontrivial
supercritical rank-one
spike `α₀ > 0`, `H = Measure.dirac 0`, `c = 1`, nested i.i.d. Rademacher arrays). -/
theorem spiked_sampleCovariance_rankOne_bbp_baseCase {α₀ : ℝ} (hα : 0 < α₀) :
    (∀ i : Fin 1, silversteinSpikeThreshold 1 (Measure.dirac 0) < α₀ →
      ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
        (fun k ↦
          (Matrix.isHermitian_anisotropicSampleCovariance
            (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0))
            (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue i.val)
        atTop (𝓝 (silversteinPsi 1 (Measure.dirac 0) α₀))) ∧
    (∀ i : Fin 1, α₀ ≤ silversteinSpikeThreshold 1 (Measure.dirac 0) →
      ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
        (fun k ↦
          (Matrix.isHermitian_anisotropicSampleCovariance
            (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0))
            (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue i.val)
        atTop (𝓝 (generalizedMPBulkEdge 1 (Measure.dirac 0)))) ∧
    (∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
      (fun k ↦
        (Matrix.isHermitian_anisotropicSampleCovariance
          (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then α₀ else 0))
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue 1)
      atTop (𝓝 (generalizedMPBulkEdge 1 (Measure.dirac 0)))) := by
  refine ⟨fun i _ ↦ ?_, fun _ hle ↦ ?_, ?_⟩
  · have hi : i.val = 0 := by omega
    rw [hi, silversteinPsi_dirac_zero]
    filter_upwards [ae_all_rademacherNested_rowZero_sq_eq_one] with ω hω
    have heig : ∀ k,
        (Matrix.isHermitian_anisotropicSampleCovariance
          (Matrix.diagonal (fun j : Fin (k + 2) ↦ if j.val = 0 then α₀ else 0))
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue 0 = α₀ :=
      fun k ↦ by
        simpa using nthEigenvalue_rankOne_sampleCovariance hα.le (j := 0) (by omega) (hω k)
    simp_rw [heig]; exact tendsto_const_nhds
  · rw [silversteinSpikeThreshold_dirac_zero] at hle; exact absurd hα (not_lt.mpr hle)
  · rw [generalizedMPBulkEdge_dirac_zero]
    filter_upwards [ae_all_rademacherNested_rowZero_sq_eq_one] with ω hω
    have heig : ∀ k,
        (Matrix.isHermitian_anisotropicSampleCovariance
          (Matrix.diagonal (fun j : Fin (k + 2) ↦ if j.val = 0 then α₀ else 0))
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue 1 = 0 :=
      fun k ↦ by
        simpa using nthEigenvalue_rankOne_sampleCovariance hα.le (j := 1) (by omega) (hω k)
    simp_rw [heig]; exact tendsto_const_nhds

/-! #### Hypothesis-sharpness counterexamples (under standard Lean axioms) -/

/-- Correlated infinite Rademacher array whose entries all equal the single coordinate
`ω (0, 0, 0)`. -/
def correlatedRademacherArray (ω : RademacherArraySpace) (_ : ℕ × ℕ) : ℝ :=
  ω (0, 0, 0)

/-- Definitional expansion of `correlatedRademacherArray`. -/
theorem correlatedRademacherArray_def (ω : RademacherArraySpace) (q : ℕ × ℕ) :
    correlatedRademacherArray ω q = ω (0, 0, 0) := by rfl

/-- Entrywise evaluation of `correlatedRademacherArray`. -/
@[simp, grind =]
theorem correlatedRademacherArray_apply (ω : RademacherArraySpace) (q : ℕ × ℕ) :
    correlatedRademacherArray ω q = ω (0, 0, 0) := by rfl

/-- Correlated rank-one Rademacher `(k + 2) × (k + 2)` matrix whose entries all equal the single
Rademacher coordinate `ω (0, 0, 0)`. -/
def correlatedRademacherMatrix (k : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  nestedMatrixSlice correlatedRademacherArray (k + 2) (k + 2) ω

/-- Definitional expansion of `correlatedRademacherMatrix`. -/
theorem correlatedRademacherMatrix_def (k : ℕ) (ω : RademacherArraySpace) :
    correlatedRademacherMatrix k ω =
      nestedMatrixSlice correlatedRademacherArray (k + 2) (k + 2) ω := by rfl

/-- Entrywise evaluation of `correlatedRademacherMatrix`. -/
@[simp, grind =]
theorem correlatedRademacherMatrix_apply (k : ℕ) (ω : RademacherArraySpace)
    (i j : Fin (k + 2)) : correlatedRademacherMatrix k ω i j = ω (0, 0, 0) := by
  simp [correlatedRademacherMatrix_def]

/-- The sequence of `(k + 2) × (k + 2)` identity matrices is an anisotropic population with
limiting law `Measure.dirac 1`. -/
theorem isAnisotropicPopulation_one_dirac_one :
    IsAnisotropicPopulation
      (fun k ↦ (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)) (Measure.dirac 1) := by
  refine ⟨isCompactNonnegProbMeasure_dirac_one,
    ⟨1, zero_le_one, Eventually.of_forall fun k ↦ ?_⟩, fun _ ↦ Matrix.PosSemidef.one, ?_⟩
  · refine (Matrix.PosSemidef.one (n := Fin (k + 2)) (R := ℝ)).l2_opNorm_le_of_nthEigenvalue_zero_le
      ?_
    have hdiag := nthEigenvalue_diagonal_of_antitone (d := fun _ : Fin (k + 2) ↦ (1 : ℝ))
      (fun _ _ _ ↦ le_rfl) (Matrix.isHermitian_diagonal _) (j := 0) (by omega)
    exact (Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq _ (Matrix.isHermitian_diagonal _)
      (congrArg Matrix.charpoly (Matrix.diagonal_one (n := Fin (k + 2)) (α := ℝ)).symm)
      0).trans_le hdiag.le
  · have hspec : ∀ k,
        (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ).spectralMeasure
          Matrix.PosSemidef.one.isHermitian = ⟨Measure.dirac 1, inferInstance⟩ := fun k ↦
      (Matrix.spectralMeasure_eq_of_charpoly_eq _ (Matrix.isHermitian_diagonal _)
        (congrArg Matrix.charpoly (Matrix.diagonal_one (n := Fin (k + 2)) (α := ℝ)).symm)).trans
        (spectralMeasure_diagonal_const 1 (Matrix.isHermitian_diagonal _))
    simp_rw [hspec]; exact tendsto_const_nhds

private theorem correlatedRademacherMatrix_entry_moments (k : ℕ) (i j : Fin (k + 2)) :
    Integrable (fun ω ↦ correlatedRademacherMatrix k ω i j) rademacherArrayMeasure ∧
      (∫ ω, correlatedRademacherMatrix k ω i j ∂rademacherArrayMeasure = 0) ∧
      (∫ ω, (correlatedRademacherMatrix k ω i j) ^ 2 ∂rademacherArrayMeasure = 1) ∧
      Integrable (fun ω ↦ (correlatedRademacherMatrix k ω i j) ^ 4) rademacherArrayMeasure ∧
      (∫ ω, (correlatedRademacherMatrix k ω i j) ^ 4 ∂rademacherArrayMeasure ≤ 1) := by
  have h := isStandardizedFourthMomentMatrix_rademacherMatrixSlice 0 1 1
  have h1 := h.integrable_entry 0 0
  have h2 := h.integral_entry 0 0
  have h3 := h.integral_sq_entry 0 0
  have h4 := h.integrable_pow_four_entry 0 0
  have h5 := h.integral_pow_four_entry_le 0 0
  simp only [rademacherMatrixSlice_apply, Fin.val_zero] at h1 h2 h3 h4 h5
  simpa only [correlatedRademacherMatrix_apply] using ⟨h1, h2, h3, h4, h5⟩

/-- **Sharpness counterexample 1 ((under standard Lean axioms) — dropping entry independence in the
anisotropic bulk
law)**: for `A k = 1`, `H = Measure.dirac 1`, `p k = n k = k + 2` (with `∑_k (k + 2)⁻² < ∞`),
`c = 1`, and `correlatedRademacherMatrix`, every hypothesis of the anisotropic Marchenko–Pastur
bulk law holds except entry independence, yet almost-sure weak convergence to
`generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)` fails. -/
theorem sharpness_anisotropic_sampleCovariance_not_indep :
    IsMarchenkoPasturSchedule (fun k ↦ k + 2) (fun k ↦ k + 2) 1 ∧
      Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) ∧
      IsAnisotropicPopulation
        (fun k ↦ (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)) (Measure.dirac 1) ∧
      (∀ k i j,
        Integrable (fun ω ↦ correlatedRademacherMatrix k ω i j) rademacherArrayMeasure ∧
        (∫ ω, correlatedRademacherMatrix k ω i j ∂rademacherArrayMeasure = 0) ∧
        (∫ ω, (correlatedRademacherMatrix k ω i j) ^ 2 ∂rademacherArrayMeasure = 1) ∧
        Integrable (fun ω ↦ (correlatedRademacherMatrix k ω i j) ^ 4) rademacherArrayMeasure ∧
        (∫ ω, (correlatedRademacherMatrix k ω i j) ^ 4 ∂rademacherArrayMeasure ≤ 1)) ∧
      ¬ (∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
        (fun k ↦
          (Matrix.anisotropicSampleCovariance (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
            (correlatedRademacherMatrix k ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance _ _))
        atTop
        (𝓝 ⟨generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1),
          (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
            zero_lt_one isCompactNonnegProbMeasure_dirac_one).isProbabilityMeasure⟩)) := by
  refine ⟨isMarchenkoPasturSchedule_add_two, summable_inv_sq_add_two,
    isAnisotropicPopulation_one_dirac_one, correlatedRademacherMatrix_entry_moments,
    fun hlim ↦ ?_⟩
  have hsq : ∀ᵐ ω ∂rademacherArrayMeasure, (ω (0, 0, 0)) ^ 2 = 1 := by
    simpa only [rademacherMatrixSlice_apply, Fin.val_zero] using
      ae_sq_rademacherMatrixSlice_eq_one 0 1 1 0 0
  obtain ⟨ω, hω_lim, hω_sq⟩ := (hlim.and hsq).exists
  have := (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
    zero_lt_one isCompactNonnegProbMeasure_dirac_one).isProbabilityMeasure
  have hcdf_mp := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hω_lim
    ((Measure.continuousAt_cdf_iff (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1))
      (1 / 2)).2 (generalizedMarchenkoPasturMeasure_one_dirac_one_singleton (1 / 2)))
  have hmat : ∀ k,
      Matrix.anisotropicSampleCovariance (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
        (correlatedRademacherMatrix k ω) =
      Matrix.vecMulVec (fun _ : Fin (k + 2) ↦ (1 : ℝ)) (fun _ : Fin (k + 2) ↦ (1 : ℝ)) := by
    intro k
    have hsqrt1 : CFC.sqrt (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) = 1 := by
      rw [← Matrix.diagonal_one, cfc_sqrt_diagonal_of_nonneg (fun _ ↦ zero_le_one)]
      simp [Matrix.diagonal_one]
    rw [Matrix.anisotropicSampleCovariance_def, hsqrt1, Matrix.one_mul, Matrix.mul_one]
    ext a b
    simp only [Matrix.sampleCovariance_apply, Fintype.card_fin, smul_eq_mul, star_trivial,
      correlatedRademacherMatrix_apply, Matrix.vecMulVec_apply, mul_one]
    have hsum : (∑ _ : Fin (k + 2), ω (0, 0, 0) * ω (0, 0, 0)) = ((k + 2 : ℕ) : ℝ) := by
      have h1 : ω (0, 0, 0) * ω (0, 0, 0) = 1 := by rw [← sq]; exact hω_sq
      simp [h1]
    rw [hsum]
    have hk_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  have hto_dirac : Tendsto
      (fun k ↦
        (Matrix.anisotropicSampleCovariance (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
          (correlatedRademacherMatrix k ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _))
      atTop (𝓝 ⟨Measure.dirac 0, inferInstance⟩) := by
    have hzero_lim : Tendsto
        (fun k ↦ (Matrix.diagonal (fun _ : Fin (k + 2) ↦ (0 : ℝ))).spectralMeasure
          (Matrix.isHermitian_diagonal _))
        atTop (𝓝 ⟨Measure.dirac 0, inferInstance⟩) := by
      simp_rw [spectralMeasure_diagonal_const]; exact tendsto_const_nhds
    refine (Matrix.tendsto_spectralMeasure_iff_of_rank_sub_div_card_tendsto_zero _ _ _ _ ?_).mpr
      hzero_lim
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2))
    rw [hmat k, Matrix.diagonal_zero, sub_zero, Fintype.card_fin]
    have hle : ((Matrix.vecMulVec (fun _ : Fin (k + 2) ↦ (1 : ℝ))
        (fun _ : Fin (k + 2) ↦ (1 : ℝ))).rank : ℝ) ≤ 1 := by
      simpa using (Nat.cast_le (α := ℝ)).mpr
        (Matrix.rank_vecMulVec_le (fun _ : Fin (k + 2) ↦ (1 : ℝ)) (fun _ : Fin (k + 2) ↦ (1 : ℝ)))
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
  have hdirac_cont : ContinuousAt (cdf (Measure.dirac (0 : ℝ))) (1 / 2) :=
    (Measure.continuousAt_cdf_iff (Measure.dirac (0 : ℝ)) (1 / 2)).2 <| by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  have hcdf_dirac := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hto_dirac hdirac_cont
  have heq_cdf : cdf (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)) (1 / 2) =
      cdf (Measure.dirac (0 : ℝ)) (1 / 2) := tendsto_nhds_unique hcdf_mp hcdf_dirac
  have hcdf0_eq : cdf (Measure.dirac (0 : ℝ)) (1 / 2) = 1 := by
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (by norm_num : (0 : ℝ) ∈ Set.Iic (1 / 2))]
    simp
  linarith [cdf_generalizedMarchenkoPasturMeasure_one_dirac_one_half_lt_one]

/-- **Sharpness counterexample 2 ((under standard Lean axioms) — dropping entry independence in the
generalized BBP
phase transition)**: for `canonicalSpikedDiagVec`, `H = Measure.dirac 1`, `r = 1`, `α = 4`,
strictly increasing `p k = n k = k + 2`, `c = 1`, and the correlated infinite array
`correlatedRademacherArray`, every hypothesis of the generalized BBP theorem holds except entry
independence, yet `λ_1(S_k) = 0` identically and never converges to
`generalizedMPBulkEdge 1 (Measure.dirac 1) = 4`. -/
theorem sharpness_spiked_sampleCovariance_not_indep :
    IsMarchenkoPasturSchedule (fun k ↦ k + 2) (fun k ↦ k + 2) 1 ∧
      StrictMono (fun k : ℕ ↦ k + 2) ∧
      IsSpikedPopulation
        (fun k ↦ Matrix.diagonal (canonicalSpikedDiagVec k))
        (fun _ : Fin 1 ↦ (4 : ℝ)) (Measure.dirac 1) ∧
      (∀ q : ℕ × ℕ,
        IdentDistrib (fun ω ↦ correlatedRademacherArray ω q)
          (fun ω ↦ correlatedRademacherArray ω (0, 0))
          rademacherArrayMeasure rademacherArrayMeasure) ∧
      Integrable (fun ω ↦ correlatedRademacherArray ω (0, 0)) rademacherArrayMeasure ∧
      (∫ ω, correlatedRademacherArray ω (0, 0) ∂rademacherArrayMeasure = 0) ∧
      (∫ ω, (correlatedRademacherArray ω (0, 0)) ^ 2 ∂rademacherArrayMeasure = 1) ∧
      Integrable (fun ω ↦ (correlatedRademacherArray ω (0, 0)) ^ 4) rademacherArrayMeasure ∧
      (∫ ω, (correlatedRademacherArray ω (0, 0)) ^ 4 ∂rademacherArrayMeasure ≤ 1) ∧
      ¬ (∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
        (fun k ↦
          (Matrix.isHermitian_anisotropicSampleCovariance
            (Matrix.diagonal (canonicalSpikedDiagVec k))
            (nestedMatrixSlice correlatedRademacherArray (k + 2) (k + 2) ω)).nthEigenvalue 1)
        atTop (𝓝 (generalizedMPBulkEdge 1 (Measure.dirac 1)))) := by
  have hm := correlatedRademacherMatrix_entry_moments 0 0 0
  simp only [correlatedRademacherMatrix_apply] at hm
  refine ⟨isMarchenkoPasturSchedule_add_two, fun _ _ hlt ↦ Nat.add_lt_add_right hlt 2,
    isSpikedPopulation_canonicalSpikedDiag,
    fun _ ↦ IdentDistrib.refl (measurable_pi_apply (0, 0, 0)).aemeasurable,
    hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, fun hlim ↦ ?_⟩
  rw [generalizedMPBulkEdge_one_dirac_one] at hlim
  obtain ⟨ω, hω⟩ := hlim.exists
  have heig1 : ∀ k,
      (Matrix.isHermitian_anisotropicSampleCovariance
        (Matrix.diagonal (canonicalSpikedDiagVec k))
        (nestedMatrixSlice correlatedRademacherArray (k + 2) (k + 2) ω)).nthEigenvalue 1 = 0 := by
    intro k
    have hge : 0 ≤ (Matrix.isHermitian_anisotropicSampleCovariance
        (Matrix.diagonal (canonicalSpikedDiagVec k))
        (nestedMatrixSlice correlatedRademacherArray (k + 2) (k + 2) ω)).nthEigenvalue 1 :=
      (Matrix.posSemidef_anisotropicSampleCovariance _ _).nthEigenvalue_nonneg 1
    have hd_nn : ∀ i, 0 ≤ canonicalSpikedDiagVec k i := fun i ↦ by
      simp only [canonicalSpikedDiagVec_apply]; split_ifs <;> norm_num
    let u : Fin (k + 2) → ℝ := fun i ↦ Real.sqrt (canonicalSpikedDiagVec k i) * ω (0, 0, 0)
    have hmat :
        Matrix.anisotropicSampleCovariance (Matrix.diagonal (canonicalSpikedDiagVec k))
          (nestedMatrixSlice correlatedRademacherArray (k + 2) (k + 2) ω) =
          Matrix.vecMulVec u u := by
      rw [Matrix.anisotropicSampleCovariance_def, cfc_sqrt_diagonal_of_nonneg hd_nn]
      ext a b
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sampleCovariance_apply,
        Fintype.card_fin, smul_eq_mul, star_trivial, nestedMatrixSlice_apply,
        correlatedRademacherArray_apply, Matrix.vecMulVec_apply, u]
      have hsum : (∑ _ : Fin (k + 2), ω (0, 0, 0) * ω (0, 0, 0)) =
          ((k + 2 : ℕ) : ℝ) * (ω (0, 0, 0) * ω (0, 0, 0)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hk_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]
    have hrank :
        (Matrix.anisotropicSampleCovariance (Matrix.diagonal (canonicalSpikedDiagVec k))
          (nestedMatrixSlice correlatedRademacherArray (k + 2) (k + 2) ω)).rank ≤ 1 := by
      rw [hmat]; exact Matrix.rank_vecMulVec_le u u
    have h1 : 1 < Fintype.card (Fin (k + 2)) := by simp
    have hle : (Matrix.isHermitian_anisotropicSampleCovariance
        (Matrix.diagonal (canonicalSpikedDiagVec k))
        (nestedMatrixSlice correlatedRademacherArray (k + 2) (k + 2) ω)).nthEigenvalue 1 ≤ 0 := by
      rw [(Matrix.isHermitian_anisotropicSampleCovariance _ _).nthEigenvalue_of_lt h1]
      exact (Matrix.isHermitian_anisotropicSampleCovariance _ _).eigenvalues₀_nonpos_of_rank_le
        hrank ⟨1, h1⟩ le_rfl
    exact le_antisymm hle hge
  simp_rw [heig1] at hω
  exact absurd (tendsto_nhds_unique tendsto_const_nhds hω) (by norm_num)

/-- **Sharpness counterexample 3 ((under standard Lean axioms) — dropping the no-outlier bulk
condition
`λ_r(A k) → upperSupportEdge H` in the generalized BBP phase transition)**: for the nested i.i.d.
Rademacher array `rademacherNestedArray`, strictly increasing `p k = n k = k + 2`, `r = 0`,
`H = Measure.dirac 0`, `c = 1`, and `A k = diag(10, 0, …, 0)`, the population satisfies
`IsAnisotropicPopulation A (Measure.dirac 0)` and the data satisfies
`IsStandardizedFourthMomentIIDArray`, yet `λ_0(S_k) = 10` almost surely and does not converge to
`generalizedMPBulkEdge 1 (Measure.dirac 0) = 0`. -/
theorem sharpness_spiked_sampleCovariance_outlier_in_bulk :
    IsMarchenkoPasturSchedule (fun k ↦ k + 2) (fun k ↦ k + 2) 1 ∧
      StrictMono (fun k : ℕ ↦ k + 2) ∧
      IsAnisotropicPopulation
        (fun k ↦ Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then (10 : ℝ) else 0))
        (Measure.dirac 0) ∧
      IsStandardizedFourthMomentIIDArray rademacherNestedArray rademacherArrayMeasure 1 ∧
      ¬ (∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
        (fun k ↦
          (Matrix.isHermitian_anisotropicSampleCovariance
            (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then (10 : ℝ) else 0))
            (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue 0)
        atTop (𝓝 (generalizedMPBulkEdge 1 (Measure.dirac 0)))) := by
  refine ⟨isMarchenkoPasturSchedule_add_two, fun _ _ hlt ↦ Nat.add_lt_add_right hlt 2,
    (isSpikedPopulation_rankOne_dirac_zero (by norm_num : (0 : ℝ) < 10)).isAnisotropicPopulation,
    isStandardizedFourthMomentIIDArray_rademacherNestedArray, fun hlim ↦ ?_⟩
  rw [generalizedMPBulkEdge_dirac_zero] at hlim
  obtain ⟨ω, hω_lim, hω_sq⟩ := (hlim.and ae_all_rademacherNested_rowZero_sq_eq_one).exists
  have heig0 : ∀ k,
      (Matrix.isHermitian_anisotropicSampleCovariance
        (Matrix.diagonal (fun i : Fin (k + 2) ↦ if i.val = 0 then (10 : ℝ) else 0))
        (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).nthEigenvalue 0 = 10 :=
    fun k ↦ by
      simpa using nthEigenvalue_rankOne_sampleCovariance (by norm_num : (0 : ℝ) ≤ 10)
        (j := 0) (by omega) (hω_sq k)
  simp_rw [heig0] at hω_lim
  exact absurd (tendsto_nhds_unique tendsto_const_nhds hω_lim) (by norm_num)

end StandardAxiomsBaseCasesAndSharpness

end ProbabilityTheory
