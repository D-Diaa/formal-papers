module

public import PaperLib.InformationTheory.Divergence.AugmentedDivergence.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.InformationTheory.VajdaPinsker.Basic
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Duality and Attainment for Augmented Divergences

This module establishes the nonemptiness, strong duality, topological continuity/semicontinuity,
and minimizer attainment theorems for dimension-augmented Kullback–Leibler divergences and
normalized total-variation distances between Borel probability measures on Euclidean spaces:

1. **Orthogonal extension and nonemptiness of `stiefelDensityEmbeddings`**:
   Every row-orthonormal matrix `V ∈ stiefelRowSet d n` (`d ≤ n`) and shift
   `b : EuclideanSpace ℝ (Fin d)` extend to a volume-preserving affine measurable equivalence
   `T : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))`
   whose first coordinate equals `affineStiefelProj V b`. Lifting `P.prod (stdGaussian _)` along
   `T.symm` yields `stiefelDensityEmbeddings_nonempty_of_ac` whenever `P ≪ volume`.
2. **Weak semicontinuity and projection continuity**:
   `lowerSemicontinuous_probTvDist_probabilityMeasure` on pseudo-metrizable Borel spaces,
   operator contraction `norm_toEuclideanLin_le_of_mem_stiefelRowSet`, and weak continuity
   `continuous_probabilityMeasure_map_affineStiefelProj`.
3. **Attainment of minimizers and augmented divergence duality**:
   Existence of minimizing projections and density embeddings attaining `augKLLower`, `augKLUpper`,
   `augTVLower`, and `augTVUpper` whenever `d ≤ n`, together with strong duality
   `augKLUpper_eq_augKLLower` (when `Q ≪ volume`) and `augTVUpper_eq_augTVLower` (when
   `P ≪ volume` and `Q ≪ volume`).

## Main results

* `PaperLib.InformationTheory.exists_measurePreserving_measurableEquiv_fst_eq_affineStiefelProj`,
  `PaperLib.InformationTheory.stiefelDensityEmbeddings_nonempty_of_ac`.
* `PaperLib.InformationTheory.lowerSemicontinuous_probTvDist_probabilityMeasure`,
  `PaperLib.InformationTheory.norm_toEuclideanLin_le_of_mem_stiefelRowSet`,
  `PaperLib.InformationTheory.continuous_probabilityMeasure_map_affineStiefelProj`.
* `PaperLib.InformationTheory.exists_mem_stiefelProjections_klDiv_eq_augKLLower`,
  `PaperLib.InformationTheory.exists_mem_stiefelProjections_probTvDist_eq_augTVLower`.
* `PaperLib.InformationTheory.augKLUpper_eq_augKLLower`,
  `PaperLib.InformationTheory.exists_mem_stiefelDensityEmbeddings_klDiv_eq_augKLUpper`,
  `PaperLib.InformationTheory.augTVUpper_eq_augTVLower`,
  `PaperLib.InformationTheory.exists_mem_stiefelDensityEmbeddings_probTvDist_eq_augTVUpper`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer Nature Switzerland, 2021
  (ISBN `978-3-030-61871-1`, DOI `10.1007/978-3-030-61871-1`).
* F.-P. Paty and M. Cuturi, *Subspace Robust Wasserstein Distances*, 2019
  (DOI `10.48550/arxiv.1901.08949`, `arXiv:1901.08949`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace PaperLib.InformationTheory

/-! ### 1. Orthogonal extension and nonemptiness of `stiefelDensityEmbeddings` -/

section OrthogonalExtension

private lemma exists_stiefelLinearIsometrySplit {d n : ℕ} (hdn : d ≤ n)
    {V : Matrix (Fin d) (Fin n) ℝ} (hV : V ∈ stiefelRowSet d n) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
      ∀ x : EuclideanSpace ℝ (Fin n), (L x).fst = V.toEuclideanLin x := by
  have hVV : V * V.conjTranspose = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using mem_stiefelRowSet_iff.mp hV
  obtain ⟨Q, hQmul, hQsub⟩ :=
    Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq V (Fin.castLE_injective hdn) hVV
  let U : Matrix.unitaryGroup (Fin n) ℝ := ⟨Q, Matrix.mem_unitaryGroup_iff.mpr hQmul⟩
  let e : Fin d ⊕ Fin (n - d) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hdn))
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv U).trans
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).trans
        (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d ⊕ Fin (n - d) ↦ ℝ)))
  refine ⟨L, fun x ↦ ?_⟩
  ext i
  have he_inl : e (Sum.inl i) = Fin.castLE hdn i := by
    apply Fin.ext
    simp [e, finSumFinEquiv]
  have hentry : ∀ j, Q (Fin.castLE hdn i) j = V i j := fun j ↦ by
    simpa [Matrix.submatrix_apply] using congr_fun (congr_fun hQsub i) j
  dsimp only [L]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  change (Q.mulVec x.ofLp) (e.symm.symm (Sum.inl i)) = ∑ j, V i j * x.ofLp j
  rw [Equiv.symm_symm, he_inl, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hentry j]

private lemma stdGaussian_absolutelyContinuous_volume (ι : Type*) [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) ≪ volume := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- Given `V ∈ stiefelRowSet d n` (`d ≤ n`) and `b : EuclideanSpace ℝ (Fin d)`, there exists a
volume-preserving affine measurable equivalence
`T : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))`
whose first coordinate equals `affineStiefelProj V b`. -/
theorem exists_measurePreserving_measurableEquiv_fst_eq_affineStiefelProj {d n : ℕ} (hdn : d ≤ n)
    {V : Matrix (Fin d) (Fin n) ℝ} (hV : V ∈ stiefelRowSet d n)
    (b : EuclideanSpace ℝ (Fin d)) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵐ
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)),
      MeasurePreserving T volume (volume.prod volume) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), (T x).1 = affineStiefelProj V b x := by
  obtain ⟨L, hL⟩ := exists_stiefelLinearIsometrySplit hdn hV
  let e₁ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) :=
    (MeasurableEquiv.toLp 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))).symm
  let e₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) :=
    (MeasurableEquiv.addRight b).prodCongr
      (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin (n - d))))
  let T : EuclideanSpace ℝ (Fin n) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) :=
    L.toMeasurableEquiv.trans (e₁.trans e₂)
  have hmp₁ : MeasurePreserving L.toMeasurableEquiv volume volume := L.measurePreserving
  have hmp₂ : MeasurePreserving e₁ volume (volume.prod volume) :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin (n - d)))
  have hmp₃ : MeasurePreserving e₂ (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_add_right volume b).prod (MeasurePreserving.id volume)
  refine ⟨T, hmp₃.comp (hmp₂.comp hmp₁), fun x ↦ ?_⟩
  change (L x).fst + b = affineStiefelProj V b x
  rw [hL x, affineStiefelProj_apply]

/-- When `d ≤ n` and `P` is a probability measure on `EuclideanSpace ℝ (Fin d)` absolutely
continuous with respect to Lebesgue measure, `stiefelDensityEmbeddings P n` is nonempty. -/
theorem stiefelDensityEmbeddings_nonempty_of_ac {d n : ℕ} (hdn : d ≤ n)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP : P ≪ volume) :
    (stiefelDensityEmbeddings P n).Nonempty := by
  obtain ⟨V, hV⟩ := (stiefelRowSet_nonempty_iff d n).mpr hdn
  obtain ⟨T, hT_mp, hT_fst⟩ :=
    exists_measurePreserving_measurableEquiv_fst_eq_affineStiefelProj hdn hV 0
  let γ : Measure (EuclideanSpace ℝ (Fin (n - d))) :=
    stdGaussian (EuclideanSpace ℝ (Fin (n - d)))
  let α : Measure (EuclideanSpace ℝ (Fin n)) := (P.prod γ).map T.symm
  have hα_prob : IsProbabilityMeasure α := inferInstance
  have hα_map : α.map (affineStiefelProj V 0) = P := by
    have hcomp : affineStiefelProj V 0 ∘ T.symm = Prod.fst := by
      funext z
      simpa [Function.comp_apply] using (hT_fst (T.symm z)).symm
    rw [Measure.map_map (measurable_affineStiefelProj V 0) T.symm.measurable, hcomp,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hα_ac : α ≪ volume := by
    have hprod_ac : P.prod γ ≪ volume.prod volume :=
      hP.prod (stdGaussian_absolutelyContinuous_volume (Fin (n - d)))
    have hvol : (volume.prod volume :
        Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))).map T.symm =
        volume :=
      hT_mp.symm.map_eq
    rw [← hvol]
    exact hprod_ac.map T.symm.measurable
  exact ⟨α, mem_stiefelDensityEmbeddings_iff.mpr
    ⟨mem_stiefelEmbeddings_iff.mpr ⟨hα_prob, V, hV, 0, hα_map⟩, hα_ac⟩⟩

end OrthogonalExtension

/-! ### 2. Weak lower semicontinuity of `probTvDist` and weak continuity of projections -/

section WeakSemicontinuity

private noncomputable def clipUnit {E : Type*} [TopologicalSpace E] (f : E →ᵇ ℝ) : E →ᵇ ℝ :=
  (f ⊓ BoundedContinuousFunction.const E 1) ⊔ BoundedContinuousFunction.const E (-1)

private lemma clipUnit_apply {E : Type*} [TopologicalSpace E] (f : E →ᵇ ℝ) (x : E) :
    clipUnit f x = max (min (f x) 1) (-1) := rfl

private lemma abs_clipUnit_le_one {E : Type*} [TopologicalSpace E] (f : E →ᵇ ℝ) (x : E) :
    |clipUnit f x| ≤ 1 := by
  rw [clipUnit_apply]
  exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩

private lemma abs_sub_clip_le {a y : ℝ} (ha : |a| ≤ 1) :
    |a - max (min y 1) (-1)| ≤ |a - y| := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  rcases le_total y (-1) with hy1 | hy1 <;> rcases le_total y 1 with hy2 | hy2
  · rw [min_eq_left hy2, max_eq_right hy1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · linarith
  · rw [min_eq_left hy2, max_eq_left hy1]
  · rw [min_eq_right hy2, max_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

private lemma probTvDist_eq_iSup_clipUnit {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.probTvDist μ ν =
      ⨆ f : E →ᵇ ℝ, (1 / 2 : ℝ) * (∫ x, clipUnit f x ∂μ - ∫ x, clipUnit f x ∂ν) := by
  have hle : ∀ f : E →ᵇ ℝ,
      (1 / 2 : ℝ) * (∫ x, clipUnit f x ∂μ - ∫ x, clipUnit f x ∂ν) ≤
        ProbabilityTheory.probTvDist μ ν := fun f ↦ by
    have hbd := ProbabilityTheory.abs_integral_sub_integral_le_two_mul_probTvDist μ ν
      (clipUnit f).continuous.measurable zero_le_one
      (ae_of_all _ fun x ↦ abs_clipUnit_le_one f x)
      (ae_of_all _ fun x ↦ abs_clipUnit_le_one f x)
    linarith [le_abs_self (∫ x, clipUnit f x ∂μ - ∫ x, clipUnit f x ∂ν)]
  have hbdd : BddAbove (range fun f : E →ᵇ ℝ ↦
      (1 / 2 : ℝ) * (∫ x, clipUnit f x ∂μ - ∫ x, clipUnit f x ∂ν)) :=
    ⟨ProbabilityTheory.probTvDist μ ν, by rintro _ ⟨f, rfl⟩; exact hle f⟩
  refine le_antisymm ?_ (ciSup_le hle)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs, hsub⟩ := exists_measurableSet_measureReal_sub_eq_probTvDist μ ν
  let h₀ : E → ℝ := fun x ↦ s.indicator (fun _ ↦ (2 : ℝ)) x - 1
  have hh₀_meas : Measurable h₀ := (measurable_const.indicator hs).sub measurable_const
  have hh₀_abs : ∀ x, |h₀ x| ≤ 1 := fun x ↦ by
    dsimp [h₀]
    by_cases hx : x ∈ s
    · simp [hx]; norm_num
    · simp [hx]
  have hh₀_int : Integrable h₀ (μ + ν) :=
    Integrable.of_bound hh₀_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hh₀_abs x)
  have hh₀_val (ρ : Measure E) [IsProbabilityMeasure ρ] :
      ∫ x, h₀ x ∂ρ = 2 * ρ.real s - 1 := by
    rw [integral_sub ((integrable_const (2 : ℝ)).indicator hs) (integrable_const 1),
      integral_indicator_const _ hs, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
      one_mul, mul_comm]
  have hdiff₀ : (1 / 2 : ℝ) * (∫ x, h₀ x ∂μ - ∫ x, h₀ x ∂ν) = ProbabilityTheory.probTvDist μ ν := by
    rw [hh₀_val μ, hh₀_val ν, ← hsub]
    ring
  obtain ⟨f, hf_int, -⟩ := hh₀_int.exists_boundedContinuous_integral_sub_le
    (show (0 : ℝ) < 2 * ε by linarith)
  let g : E →ᵇ ℝ := clipUnit f
  have hpt : ∀ x, ‖h₀ x - g x‖ ≤ ‖h₀ x - f x‖ := fun x ↦ by
    simpa [Real.norm_eq_abs, g, clipUnit_apply] using abs_sub_clip_le (hh₀_abs x)
  have hh₀_μ : Integrable h₀ μ := hh₀_int.mono_measure (Measure.le_add_right le_rfl)
  have hh₀_ν : Integrable h₀ ν := hh₀_int.mono_measure (Measure.le_add_left le_rfl)
  have hg_μ : Integrable g μ := g.integrable μ
  have hg_ν : Integrable g ν := g.integrable ν
  have hD_int : Integrable (fun x ↦ ‖h₀ x - f x‖) (μ + ν) :=
    (hh₀_int.sub (f.integrable (μ + ν))).norm
  obtain ⟨hDμ, hDν⟩ := integrable_add_measure.mp hD_int
  rw [integral_add_measure hDμ hDν] at hf_int
  have hA : |∫ x, h₀ x ∂μ - ∫ x, g x ∂μ| ≤ ∫ x, ‖h₀ x - f x‖ ∂μ := by
    rw [← integral_sub hh₀_μ hg_μ]
    calc |∫ x, (h₀ x - g x) ∂μ|
        = ‖∫ x, (h₀ x - g x) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖h₀ x - g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖h₀ x - f x‖ ∂μ := integral_mono ((hh₀_μ.sub hg_μ).norm) hDμ hpt
  have hB : |∫ x, h₀ x ∂ν - ∫ x, g x ∂ν| ≤ ∫ x, ‖h₀ x - f x‖ ∂ν := by
    rw [← integral_sub hh₀_ν hg_ν]
    calc |∫ x, (h₀ x - g x) ∂ν|
        = ‖∫ x, (h₀ x - g x) ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖h₀ x - g x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖h₀ x - f x‖ ∂ν := integral_mono ((hh₀_ν.sub hg_ν).norm) hDν hpt
  have hgap : (∫ x, h₀ x ∂μ - ∫ x, h₀ x ∂ν) - (∫ x, g x ∂μ - ∫ x, g x ∂ν) ≤ 2 * ε := by
    have h1 := (le_abs_self _).trans hA
    have h2 := (neg_le_abs _).trans hB
    linarith
  have hfg_le : ProbabilityTheory.probTvDist μ ν ≤
      (1 / 2 : ℝ) * (∫ x, clipUnit f x ∂μ - ∫ x, clipUnit f x ∂ν) + ε := by
    change ProbabilityTheory.probTvDist μ ν ≤ (1 / 2 : ℝ) * (∫ x, g x ∂μ - ∫ x, g x ∂ν) + ε
    linarith [hdiff₀]
  linarith [hfg_le, le_ciSup hbdd f]

/-- **Weak lower semicontinuity of normalized total variation**: on a pseudo-metrizable Borel
space `E`, the map `(μ, ν) ↦ probTvDist μ ν` is jointly lower semicontinuous for the topology of
weak convergence on `ProbabilityMeasure E × ProbabilityMeasure E`. -/
theorem lowerSemicontinuous_probTvDist_probabilityMeasure {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    LowerSemicontinuous fun p : ProbabilityMeasure E × ProbabilityMeasure E ↦
      ProbabilityTheory.probTvDist (p.1 : Measure E) (p.2 : Measure E) := by
  have hfun : (fun p : ProbabilityMeasure E × ProbabilityMeasure E ↦
        ProbabilityTheory.probTvDist (p.1 : Measure E) (p.2 : Measure E)) =
      fun p ↦ ⨆ f : E →ᵇ ℝ, (1 / 2 : ℝ) *
        (∫ x, clipUnit f x ∂(p.1 : Measure E) - ∫ x, clipUnit f x ∂(p.2 : Measure E)) := by
    ext p
    exact probTvDist_eq_iSup_clipUnit (p.1 : Measure E) (p.2 : Measure E)
  rw [hfun]
  refine lowerSemicontinuous_ciSup (fun p ↦ ?_) fun f ↦ Continuous.lowerSemicontinuous ?_
  · refine ⟨ProbabilityTheory.probTvDist (p.1 : Measure E) (p.2 : Measure E), ?_⟩
    rintro _ ⟨f, rfl⟩
    have hbd := ProbabilityTheory.abs_integral_sub_integral_le_two_mul_probTvDist
      (p.1 : Measure E) (p.2 : Measure E) (clipUnit f).continuous.measurable zero_le_one
      (ae_of_all _ fun x ↦ abs_clipUnit_le_one f x)
      (ae_of_all _ fun x ↦ abs_clipUnit_le_one f x)
    linarith [le_abs_self (∫ x, clipUnit f x ∂(p.1 : Measure E) -
      ∫ x, clipUnit f x ∂(p.2 : Measure E))]
  · exact continuous_const.mul
      (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          (clipUnit f)).comp continuous_fst).sub
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          (clipUnit f)).comp continuous_snd))

/-- Every matrix `V ∈ stiefelRowSet d n` induces a linear contraction on Euclidean space. -/
theorem norm_toEuclideanLin_le_of_mem_stiefelRowSet {d n : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} (hV : V ∈ stiefelRowSet d n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖V.toEuclideanLin x‖ ≤ ‖x‖ := by
  have hdn : d ≤ n := (stiefelRowSet_nonempty_iff d n).mp ⟨V, hV⟩
  obtain ⟨L, hL⟩ := exists_stiefelLinearIsometrySplit hdn hV
  rw [← hL x]
  exact (WithLp.norm_fst_le (x := L x)).trans_eq (L.norm_map x)

/-- Pushing forward a probability measure `Q` on `EuclideanSpace ℝ (Fin n)` by the affine Stiefel
projection `affineStiefelProj V b` depends weakly continuously on `(V, b)`. -/
theorem continuous_probabilityMeasure_map_affineStiefelProj {d n : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    Continuous fun p : Matrix (Fin d) (Fin n) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (Q.map (affineStiefelProj p.1 p.2)).toProbabilityMeasure := by
  have : FirstCountableTopology (Matrix (Fin d) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin d → Fin n → ℝ))
  let Qp : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := Q.toProbabilityMeasure
  refine (ProbabilityMeasure.continuous_map_of_ae_continuous Qp
    (fun p ↦ (measurable_affineStiefelProj p.1 p.2).aemeasurable)
    (ae_of_all _ fun x ↦ ?_)).congr fun p ↦ Subtype.ext rfl
  simp_rw [affineStiefelProj_apply, Matrix.toLpLin_apply]
  have hlin : Continuous fun V : Matrix (Fin d) (Fin n) ℝ ↦
      WithLp.toLp 2 (Matrix.mulVec V x.ofLp) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_id.matrix_mulVec continuous_const)
  exact (hlin.comp continuous_fst).add continuous_snd

end WeakSemicontinuity

/-! ### 3. Attainment of lower augmented divergences -/

section LowerAttainment

private lemma exists_closedBall_compl_measureReal_le {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ μ.real (Metric.closedBall (0 : E) R)ᶜ ≤ δ := by
  have hanti : Antitone fun m : ℕ ↦ (Metric.closedBall (0 : E) (m : ℝ))ᶜ := fun m n hmn ↦
    compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
  have hinter : (⋂ m : ℕ, (Metric.closedBall (0 : E) (m : ℝ))ᶜ) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact (mem_iInter.mp hx m) (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hm.le))
  have hlim : Tendsto (fun m : ℕ ↦ μ (Metric.closedBall (0 : E) (m : ℝ))ᶜ) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun m ↦ Metric.isClosed_closedBall.measurableSet.compl.nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
    simpa only [Function.comp_def, hinter, measure_empty] using ht
  have hlim_real :
      Tendsto (fun m : ℕ ↦ μ.real (Metric.closedBall (0 : E) (m : ℝ))ᶜ) atTop (𝓝 0) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using ht
  obtain ⟨m, hm⟩ := (hlim_real.eventually (Iic_mem_nhds hδ)).exists
  exact ⟨m, Nat.cast_nonneg m, hm⟩

private lemma map_affineStiefelProj_closedBall_measureReal_le {d n : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {V : Matrix (Fin d) (Fin n) ℝ} (hV : V ∈ stiefelRowSet d n)
    {b : EuclideanSpace ℝ (Fin d)} {R_P R_Q : ℝ} (hb : R_P + R_Q < ‖b‖) :
    (Q.map (affineStiefelProj V b)).real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) ≤
      Q.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_Q)ᶜ := by
  have hsub : (affineStiefelProj V b) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P ⊆
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_Q)ᶜ := by
    intro x hx
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, affineStiefelProj_apply] at hx
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    have hcon : ‖V.toEuclideanLin x‖ ≤ ‖x‖ := norm_toEuclideanLin_le_of_mem_stiefelRowSet hV x
    have htri : ‖b‖ ≤ ‖V.toEuclideanLin x + b‖ + ‖V.toEuclideanLin x‖ := by
      calc ‖b‖ = ‖(V.toEuclideanLin x + b) - V.toEuclideanLin x‖ := by simp
        _ ≤ ‖V.toEuclideanLin x + b‖ + ‖V.toEuclideanLin x‖ := norm_sub_le _ _
    linarith
  rw [measureReal_def,
    Measure.map_apply (measurable_affineStiefelProj V b) Metric.isClosed_closedBall.measurableSet,
    ← measureReal_def]
  exact measureReal_mono hsub

private lemma exists_isMinOn_stiefelRowSet_prod_closedBall {d n : ℕ} {β : Type*} [LinearOrder β]
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {F : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → β}
    (hF : LowerSemicontinuous F)
    {V₁ : Matrix (Fin d) (Fin n) ℝ} (hV₁ : V₁ ∈ stiefelRowSet d n)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ V₀ ∈ stiefelRowSet d n, ∃ b₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ V ∈ stiefelRowSet d n, ∀ b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        F (Q.map (affineStiefelProj V₀ b₀)).toProbabilityMeasure ≤
          F (Q.map (affineStiefelProj V b)).toProbabilityMeasure := by
  let S : Set (Matrix (Fin d) (Fin n) ℝ × EuclideanSpace ℝ (Fin d)) :=
    stiefelRowSet d n ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hS_ne : S.Nonempty :=
    ⟨(V₁, 0), hV₁, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hR)⟩
  have hS_cpt : IsCompact S := (isCompact_stiefelRowSet d n).prod (isCompact_closedBall 0 R)
  have hcomp_lsc : LowerSemicontinuous
      (fun p : Matrix (Fin d) (Fin n) ℝ × EuclideanSpace ℝ (Fin d) ↦
        F (Q.map (affineStiefelProj p.1 p.2)).toProbabilityMeasure) :=
    hF.comp (continuous_probabilityMeasure_map_affineStiefelProj Q)
  obtain ⟨⟨V₀, b₀⟩, ⟨hV₀, hb₀⟩, hmin₀⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hS_ne hS_cpt (hcomp_lsc.lowerSemicontinuousOn S)
  rw [isMinOn_iff] at hmin₀
  exact ⟨V₀, hV₀, b₀, hb₀, fun V hV b hb ↦ hmin₀ (V, b) ⟨hV, hb⟩⟩

/-- Attainment of the lower augmented KL divergence: when `d ≤ n`, there exists
`β ∈ stiefelProjections Q d` attaining `klDiv P β = augKLLower P Q`. -/
theorem exists_mem_stiefelProjections_klDiv_eq_augKLLower {d n : ℕ} (hdn : d ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ β ∈ stiefelProjections Q d, klDiv P β = augKLLower P Q := by
  by_cases htop : augKLLower P Q = ⊤
  · obtain ⟨β, hβ⟩ := stiefelProjections_nonempty_of_le (Q := Q) hdn
    rw [htop]
    exact ⟨β, hβ, le_antisymm le_top (by simpa [htop] using augKLLower_le_klDiv_of_mem P hβ)⟩
  let C : ℝ := (augKLLower P Q).toReal + 1
  have hC_eq : ENNReal.ofReal C = augKLLower P Q + 1 := by
    dsimp [C]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal htop,
      ENNReal.ofReal_one]
  have hlt : augKLLower P Q < ENNReal.ofReal C := by
    rw [hC_eq]
    exact ENNReal.lt_add_right htop one_ne_zero
  rw [augKLLower_def] at hlt
  obtain ⟨β₁, hlt₁⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hβ₁, hkl₁⟩ := iInf_lt_iff.mp hlt₁
  obtain ⟨_, V₁, hV₁, b₁, hmap₁⟩ := mem_stiefelProjections_iff.mp hβ₁
  let t : ℝ := 2 * (C + 1)
  have ht_pos : 0 < t := by positivity
  let δ : ℝ := 1 / (2 * Real.exp t)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R_P, hRP_nn, hRP⟩ :=
    exists_closedBall_compl_measureReal_le P (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨R_Q, hRQ_nn, hRQ⟩ := exists_closedBall_compl_measureReal_le Q hδ_pos
  have hP_ball : (1 / 2 : ℝ) ≤ P.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) := by
    have hc := probReal_compl_eq_one_sub (μ := P)
      (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R_P)).measurableSet
    linarith
  let R : ℝ := R_P + R_Q
  have hR_nn : 0 ≤ R := add_nonneg hRP_nn hRQ_nn
  have hout : ∀ (V : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin d)),
      V ∈ stiefelRowSet d n → R < ‖b‖ →
      ENNReal.ofReal C < klDiv P (Q.map (affineStiefelProj V b)) := by
    intro V b hV hb
    have hball_le :
        (Q.map (affineStiefelProj V b)).real
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) ≤ δ :=
      (map_affineStiefelProj_closedBall_measureReal_le Q hV hb).trans hRQ
    have hkl_ge := TauCeti.ofReal_mul_measureReal_sub_le_klDiv
      (μ := P) (ν := Q.map (affineStiefelProj V b))
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) t
    have hexp_mul : (Real.exp t - 1) * δ ≤ 1 / 2 := by
      dsimp [δ]
      rw [mul_one_div, div_le_iff₀ (mul_pos two_pos (Real.exp_pos t))]
      linarith [Real.exp_pos t]
    have hreal_gt : C < t * P.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) -
        (Real.exp t - 1) *
          (Q.map (affineStiefelProj V b)).real
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) := by
      have ht_half : C + 1 = t * (1 / 2 : ℝ) := by dsimp [t]; ring
      have h1 : C + 1 ≤ t * P.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) := by
        rw [ht_half]
        exact mul_le_mul_of_nonneg_left hP_ball ht_pos.le
      have h2 : (Real.exp t - 1) *
          (Q.map (affineStiefelProj V b)).real
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) ≤
          (Real.exp t - 1) * δ :=
        mul_le_mul_of_nonneg_left hball_le
          (sub_nonneg.mpr (Real.one_le_exp ht_pos.le))
      linarith [h1, h2, hexp_mul]
    have hC_pos : 0 < C := by dsimp [C]; positivity
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hreal_gt).trans_le hkl_ge
  have hb₁ : b₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hnot
    have hgt := hout V₁ b₁ hV₁ (lt_of_not_ge hnot)
    rw [hmap₁] at hgt
    exact hgt.not_ge hkl₁.le
  let Pp : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := P.toProbabilityMeasure
  have hF_lsc : LowerSemicontinuous fun μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦
      klDiv P (μ : Measure (EuclideanSpace ℝ (Fin d))) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_const.prodMk continuous_id : Continuous fun μ ↦ (Pp, μ))
  obtain ⟨V₀, hV₀, b₀, _, hmin₀⟩ :=
    exists_isMinOn_stiefelRowSet_prod_closedBall Q hF_lsc hV₁ hR_nn
  let β₀ : Measure (EuclideanSpace ℝ (Fin d)) := Q.map (affineStiefelProj V₀ b₀)
  have hβ₀ : β₀ ∈ stiefelProjections Q d :=
    map_affineStiefelProj_mem_stiefelProjections hV₀ b₀
  have hβ₀_le_C : klDiv P β₀ ≤ ENNReal.ofReal C :=
    (hmin₀ V₁ hV₁ b₁ hb₁).trans (by simpa [hmap₁] using hkl₁.le)
  refine ⟨β₀, hβ₀, le_antisymm ?_ (augKLLower_le_klDiv_of_mem P hβ₀)⟩
  rw [augKLLower_def]
  refine le_iInf₂ fun β hβ ↦ ?_
  obtain ⟨_, V, hV, b, hmap⟩ := mem_stiefelProjections_iff.mp hβ
  by_cases hb : ‖b‖ ≤ R
  · rw [← hmap]
    exact hmin₀ V hV b (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hb))
  · rw [← hmap]
    exact hβ₀_le_C.trans (hout V b hV (lt_of_not_ge hb)).le

/-- Attainment of the lower augmented normalized total-variation distance: when `d ≤ n`, there
exists `β ∈ stiefelProjections Q d` attaining `probTvDist P β = augTVLower P Q`. -/
theorem exists_mem_stiefelProjections_probTvDist_eq_augTVLower {d n : ℕ} (hdn : d ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ β ∈ stiefelProjections Q d, ProbabilityTheory.probTvDist P β = augTVLower P Q := by
  by_cases h1 : augTVLower P Q = 1
  · obtain ⟨β, hβ⟩ := stiefelProjections_nonempty_of_le (Q := Q) hdn
    have hprob_β : IsProbabilityMeasure β := (mem_stiefelProjections_iff.mp hβ).1
    rw [h1]
    exact ⟨β, hβ, le_antisymm (ProbabilityTheory.probTvDist_le_one P β)
      (h1 ▸ augTVLower_le_probTvDist_of_mem P hβ)⟩
  have hlt1 : augTVLower P Q < 1 := lt_of_le_of_ne (augTVLower_le_one P Q hdn) h1
  let η : ℝ := (1 + augTVLower P Q) / 2
  have hη_gt : augTVLower P Q < η := by dsimp [η]; linarith
  have hne_im : ((fun β ↦ ProbabilityTheory.probTvDist P β) '' stiefelProjections Q d).Nonempty :=
    (stiefelProjections_nonempty_of_le (Q := Q) hdn).image _
  have hlt_sInf :
      sInf ((fun β ↦ ProbabilityTheory.probTvDist P β) '' stiefelProjections Q d) < η := by
    rwa [← augTVLower_def]
  obtain ⟨_, ⟨β₁, hβ₁, rfl⟩, htv₁⟩ := (csInf_lt_iff ⟨0, by
    rintro _ ⟨_, _, rfl⟩
    exact ProbabilityTheory.probTvDist_nonneg _ _⟩ hne_im).mp hlt_sInf
  obtain ⟨_, V₁, hV₁, b₁, hmap₁⟩ := mem_stiefelProjections_iff.mp hβ₁
  let δ : ℝ := (1 - η) / 4
  have hδ_pos : 0 < δ := by dsimp [δ, η]; linarith
  obtain ⟨R_P, hRP_nn, hRP⟩ := exists_closedBall_compl_measureReal_le P hδ_pos
  obtain ⟨R_Q, hRQ_nn, hRQ⟩ := exists_closedBall_compl_measureReal_le Q hδ_pos
  have hP_ball : 1 - δ ≤ P.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) := by
    have hc := probReal_compl_eq_one_sub (μ := P)
      (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R_P)).measurableSet
    linarith
  let R : ℝ := R_P + R_Q
  have hR_nn : 0 ≤ R := add_nonneg hRP_nn hRQ_nn
  have hout : ∀ (V : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin d)),
      V ∈ stiefelRowSet d n → R < ‖b‖ →
      η < ProbabilityTheory.probTvDist P (Q.map (affineStiefelProj V b)) := by
    intro V b hV hb
    have hball_le :
        (Q.map (affineStiefelProj V b)).real
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) ≤ δ :=
      (map_affineStiefelProj_closedBall_measureReal_le Q hV hb).trans hRQ
    have hsub_le := ProbabilityTheory.abs_measureReal_sub_le_probTvDist P
      (Q.map (affineStiefelProj V b))
      (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R_P)).measurableSet
    have h1 : 1 - 2 * δ ≤
        P.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) -
          (Q.map (affineStiefelProj V b)).real
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_P) := by
      linarith
    have h2 : η < 1 - 2 * δ := by dsimp [δ, η]; linarith
    exact h2.trans_le (h1.trans ((le_abs_self _).trans hsub_le))
  have hb₁ : b₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hnot
    have hgt := hout V₁ b₁ hV₁ (lt_of_not_ge hnot)
    rw [hmap₁] at hgt
    exact hgt.not_ge htv₁.le
  let Pp : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := P.toProbabilityMeasure
  have hF_lsc : LowerSemicontinuous fun μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦
      ProbabilityTheory.probTvDist P (μ : Measure (EuclideanSpace ℝ (Fin d))) :=
    lowerSemicontinuous_probTvDist_probabilityMeasure.comp
      (continuous_const.prodMk continuous_id : Continuous fun μ ↦ (Pp, μ))
  obtain ⟨V₀, hV₀, b₀, _, hmin₀⟩ :=
    exists_isMinOn_stiefelRowSet_prod_closedBall Q hF_lsc hV₁ hR_nn
  let β₀ : Measure (EuclideanSpace ℝ (Fin d)) := Q.map (affineStiefelProj V₀ b₀)
  have hβ₀ : β₀ ∈ stiefelProjections Q d :=
    map_affineStiefelProj_mem_stiefelProjections hV₀ b₀
  have hβ₀_le_η : ProbabilityTheory.probTvDist P β₀ ≤ η :=
    (hmin₀ V₁ hV₁ b₁ hb₁).trans (by simpa [hmap₁] using htv₁.le)
  refine ⟨β₀, hβ₀, le_antisymm ?_ (augTVLower_le_probTvDist_of_mem P hβ₀)⟩
  rw [augTVLower_def]
  refine le_csInf hne_im ?_
  rintro _ ⟨β, hβ, rfl⟩
  obtain ⟨_, V, hV, b, hmap⟩ := mem_stiefelProjections_iff.mp hβ
  by_cases hb : ‖b‖ ≤ R
  · rw [← hmap]
    exact hmin₀ V hV b (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hb))
  · rw [← hmap]
    exact hβ₀_le_η.trans (hout V b hV (lt_of_not_ge hb)).le

end LowerAttainment

/-! ### 4. Augmented divergence duality and attainment of upper divergences -/

section DualityAndUpperAttainment

private lemma exists_mem_stiefelDensityEmbeddings_klDiv_eq_of_mem {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQ : Q ≪ volume)
    {β : Measure (EuclideanSpace ℝ (Fin d))} (hβ : β ∈ stiefelProjections Q d)
    (hfin : klDiv P β ≠ ⊤) :
    ∃ α ∈ stiefelDensityEmbeddings P n, klDiv α Q = klDiv P β := by
  obtain ⟨hprob_β, V, hV, b, hmap⟩ := mem_stiefelProjections_iff.mp hβ
  have : IsProbabilityMeasure (Q.map (affineStiefelProj V b)) := hmap ▸ hprob_β
  have : P.HaveLebesgueDecomposition (Q.map (affineStiefelProj V b)) :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite P (Q.map (affineStiefelProj V b))
  have hac : P ≪ Q.map (affineStiefelProj V b) := by
    rw [hmap]
    exact (klDiv_ne_top_iff.mp hfin).1
  let α : Measure (EuclideanSpace ℝ (Fin n)) := Q.fitLaw (affineStiefelProj V b) P
  have hα_map : α.map (affineStiefelProj V b) = P :=
    Measure.map_fitLaw_of_absolutelyContinuous (measurable_affineStiefelProj V b) hac
  have hα_prob : IsProbabilityMeasure α := ⟨by
    rw [← preimage_univ (f := affineStiefelProj V b),
      ← Measure.map_apply (measurable_affineStiefelProj V b) MeasurableSet.univ,
      hα_map, measure_univ]⟩
  have hα_mem : α ∈ stiefelDensityEmbeddings P n :=
    mem_stiefelDensityEmbeddings_iff.mpr
      ⟨mem_stiefelEmbeddings_iff.mpr ⟨hα_prob, V, hV, b, hα_map⟩,
        Measure.fitLaw_absolutelyContinuous.trans hQ⟩
  refine ⟨α, hα_mem, ?_⟩
  rw [TauCeti.klDiv_fitLaw (measurable_affineStiefelProj V b) hac, hmap]

/-- Strong duality for augmented KL divergence: when `d ≤ n` and `Q ≪ volume`,
`augKLUpper P Q = augKLLower P Q`. -/
theorem augKLUpper_eq_augKLLower {d n : ℕ} (hdn : d ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQ : Q ≪ volume) :
    augKLUpper P Q = augKLLower P Q := by
  refine le_antisymm ?_ (augKLLower_le_augKLUpper P Q)
  obtain ⟨β, hβ, hkl⟩ := exists_mem_stiefelProjections_klDiv_eq_augKLLower hdn P Q
  by_cases htop : augKLLower P Q = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨α, hα, hkl_eq⟩ := exists_mem_stiefelDensityEmbeddings_klDiv_eq_of_mem hQ hβ (hkl ▸ htop)
  exact (augKLUpper_le_klDiv_of_mem Q hα).trans_eq (hkl_eq.trans hkl)

/-- Attainment of the upper augmented KL divergence: when `d ≤ n`, `P ≪ volume`, and
`Q ≪ volume`, there exists `α ∈ stiefelDensityEmbeddings P n` attaining
`klDiv α Q = augKLUpper P Q`. -/
theorem exists_mem_stiefelDensityEmbeddings_klDiv_eq_augKLUpper {d n : ℕ} (hdn : d ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P ≪ volume) (hQ : Q ≪ volume) :
    ∃ α ∈ stiefelDensityEmbeddings P n, klDiv α Q = augKLUpper P Q := by
  have hdual := augKLUpper_eq_augKLLower hdn P Q hQ
  by_cases htop : augKLLower P Q = ⊤
  · obtain ⟨α, hα⟩ := stiefelDensityEmbeddings_nonempty_of_ac hdn hP
    rw [hdual, htop]
    exact ⟨α, hα, le_antisymm le_top (by
      simpa [hdual, htop] using augKLUpper_le_klDiv_of_mem Q hα)⟩
  obtain ⟨β, hβ, hkl⟩ := exists_mem_stiefelProjections_klDiv_eq_augKLLower hdn P Q
  obtain ⟨α, hα, hkl_eq⟩ := exists_mem_stiefelDensityEmbeddings_klDiv_eq_of_mem hQ hβ (hkl ▸ htop)
  exact ⟨α, hα, hkl_eq.trans (hkl.trans hdual.symm)⟩

private lemma exists_mem_stiefelDensityEmbeddings_probTvDist_eq {d n : ℕ} (hdn : d ≤ n)
    {P : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P ≪ volume) (hQ : Q ≪ volume)
    {V : Matrix (Fin d) (Fin n) ℝ} (hV : V ∈ stiefelRowSet d n)
    (b : EuclideanSpace ℝ (Fin d)) :
    ∃ α ∈ stiefelDensityEmbeddings P n,
      ProbabilityTheory.probTvDist α Q =
        ProbabilityTheory.probTvDist P (Q.map (affineStiefelProj V b)) := by
  obtain ⟨T, hT_mp, hT_fst⟩ :=
    exists_measurePreserving_measurableEquiv_fst_eq_affineStiefelProj hdn hV b
  let β : Measure (EuclideanSpace ℝ (Fin d)) := Q.map (affineStiefelProj V b)
  let Qtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) := Q.map T
  have hQtilde_fst : Qtilde.map Prod.fst = β := by
    have hcomp : Prod.fst ∘ T = affineStiefelProj V b := funext hT_fst
    rw [Measure.map_map measurable_fst T.measurable, hcomp]
  have hQtilde_ac : Qtilde ≪ volume.prod volume := by
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).map T = volume.prod volume :=
      hT_mp.map_eq
    rw [← hvol]
    exact hQ.map T.measurable
  have hβ_prob : IsProbabilityMeasure β := inferInstance
  have : P.HaveLebesgueDecomposition β := Measure.haveLebesgueDecomposition_of_sigmaFinite P β
  let P_ac : Measure (EuclideanSpace ℝ (Fin d)) := β.withDensity (P.rnDeriv β)
  let P_sing : Measure (EuclideanSpace ℝ (Fin d)) := P.singularPart β
  have hP_ac_le : P_ac ≤ P := Measure.withDensity_rnDeriv_le P β
  have hP_sing_le : P_sing ≤ P := Measure.singularPart_le P β
  have hP_ac_fin : IsFiniteMeasure P_ac := isFiniteMeasure_of_le P hP_ac_le
  have hP_sing_fin : IsFiniteMeasure P_sing := isFiniteMeasure_of_le P hP_sing_le
  have hP_decomp : P_sing + P_ac = P := (Measure.haveLebesgueDecomposition_add P β).symm
  let γ : Measure (EuclideanSpace ℝ (Fin (n - d))) :=
    stdGaussian (EuclideanSpace ℝ (Fin (n - d)))
  let α_ac : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) :=
    Qtilde.fitLaw Prod.fst P_ac
  let α_sing : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) :=
    P_sing.prod γ
  let α_tilde := α_ac + α_sing
  let α : Measure (EuclideanSpace ℝ (Fin n)) := α_tilde.map T.symm
  have : IsProbabilityMeasure (Qtilde.map Prod.fst) := hQtilde_fst.symm ▸ hβ_prob
  have : IsFiniteMeasure P_ac := hP_ac_fin
  have : P_ac.HaveLebesgueDecomposition (Qtilde.map Prod.fst) :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite P_ac (Qtilde.map Prod.fst)
  have hα_ac_eq : α_ac = Qtilde.withDensity (fun z ↦ P.rnDeriv β z.1) := by
    have h1 : Qtilde.fitLaw Prod.fst ((Qtilde.map Prod.fst).withDensity (P.rnDeriv β)) =
        Qtilde.withDensity (fun z ↦ P.rnDeriv β z.1) :=
      Measure.fitLaw_withDensity measurable_fst (P.measurable_rnDeriv β).aemeasurable
    rwa [hQtilde_fst] at h1
  have hα_ac_map : α_ac.map Prod.fst = P_ac := by
    apply Measure.map_fitLaw_of_absolutelyContinuous measurable_fst
    rw [hQtilde_fst]
    exact withDensity_absolutelyContinuous β _
  have hα_sing_map : α_sing.map Prod.fst = P_sing := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hα_tilde_map : α_tilde.map Prod.fst = P := by
    rw [Measure.map_add _ _ measurable_fst, hα_ac_map, hα_sing_map, add_comm, hP_decomp]
  have hα_tilde_prob : IsProbabilityMeasure α_tilde := ⟨by
    rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      hα_tilde_map, measure_univ]⟩
  have hα_prob : IsProbabilityMeasure α := inferInstance
  have hα_ac_fin : IsFiniteMeasure α_ac :=
    Measure.isFiniteMeasure_fitLaw measurable_fst
  have hα_sing_fin : IsFiniteMeasure α_sing := inferInstance
  have hα_map : α.map (affineStiefelProj V b) = P := by
    have hcomp : affineStiefelProj V b ∘ T.symm = Prod.fst := by
      funext z
      simpa [Function.comp_apply] using (hT_fst (T.symm z)).symm
    rw [Measure.map_map (measurable_affineStiefelProj V b) T.symm.measurable, hcomp,
      hα_tilde_map]
  have hα_ac_vol : α_ac ≪ volume.prod volume :=
    Measure.fitLaw_absolutelyContinuous.trans hQtilde_ac
  have hα_sing_vol : α_sing ≪ volume.prod volume :=
    ((Measure.absolutelyContinuous_of_le hP_sing_le).trans hP).prod
      (stdGaussian_absolutelyContinuous_volume (Fin (n - d)))
  have hα_vol : α ≪ volume := by
    have hvol : (volume.prod volume :
        Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))).map T.symm =
        volume :=
      hT_mp.symm.map_eq
    rw [← hvol]
    exact (hα_ac_vol.add_left hα_sing_vol).map T.symm.measurable
  refine ⟨α, mem_stiefelDensityEmbeddings_iff.mpr
    ⟨mem_stiefelEmbeddings_iff.mpr ⟨hα_prob, V, hV, b, hα_map⟩, hα_vol⟩, ?_⟩
  have hT_tv : ProbabilityTheory.probTvDist α Q =
      ProbabilityTheory.probTvDist α_tilde Qtilde := by
    have hαT : α.map T = α_tilde := by
      rw [Measure.map_map T.measurable T.symm.measurable]
      simp
    rw [← ProbabilityTheory.probTvDist_map_eq_of_measurableEquiv T α Q, hαT]
  rw [hT_tv]
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hPsing_S, hβ_Sc⟩ := Measure.mutuallySingular_singularPart P β
    let A : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 ≤ P.rnDeriv β x}
    have hA : MeasurableSet A := measurableSet_le measurable_const (P.measurable_rnDeriv β)
    let S' : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) := Prod.fst ⁻¹' S
    let A' : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) := Prod.fst ⁻¹' A
    have hS' : MeasurableSet S' := hS.preimage measurable_fst
    have hA' : MeasurableSet A' := hA.preimage measurable_fst
    have hα_sing_S' : α_sing S' = 0 := by
      rw [show S' = S ×ˢ univ by ext ⟨x, y⟩; simp [S'], Measure.prod_prod, hPsing_S, zero_mul]
    have hQtilde_S'c : Qtilde S'ᶜ = 0 := by
      have hpre : S'ᶜ = Prod.fst ⁻¹' Sᶜ := rfl
      rw [hpre, ← Measure.map_apply measurable_fst hS.compl, hQtilde_fst, hβ_Sc]
    have hα_ac_S'c : α_ac S'ᶜ = 0 := Measure.fitLaw_absolutelyContinuous hQtilde_S'c
    have hP_ac_Sc : P_ac Sᶜ = 0 := withDensity_absolutelyContinuous β _ hβ_Sc
    have hP_sing_SA : P_sing (S ∩ A) = 0 := measure_mono_null inter_subset_left hPsing_S
    let E₀ : Set (EuclideanSpace ℝ (Fin d)) := (S ∩ A) ∪ Sᶜ
    have hE₀ : MeasurableSet E₀ := (hS.inter hA).union hS.compl
    have hdisj_E₀ : Disjoint (S ∩ A) Sᶜ :=
      disjoint_compl_right.mono_left inter_subset_left
    have hE₀_bound : (P_ac.real (S ∩ A) - β.real (S ∩ A)) + P_sing.real Sᶜ ≤
        ProbabilityTheory.probTvDist P β := by
      have hP_SA : P.real (S ∩ A) = P_ac.real (S ∩ A) := by
        rw [← hP_decomp, measureReal_add_apply, measureReal_def P_sing, hP_sing_SA,
          ENNReal.toReal_zero, zero_add]
      have hP_Sc : P.real Sᶜ = P_sing.real Sᶜ := by
        rw [← hP_decomp, measureReal_add_apply, measureReal_def P_ac, hP_ac_Sc,
          ENNReal.toReal_zero, add_zero]
      have hβ_Sc_r : β.real Sᶜ = 0 := by simp [measureReal_def, hβ_Sc]
      have hdiff :
          P.real E₀ - β.real E₀ = (P_ac.real (S ∩ A) - β.real (S ∩ A)) + P_sing.real Sᶜ := by
        rw [measureReal_union hdisj_E₀ hS.compl, measureReal_union hdisj_E₀ hS.compl,
          hP_SA, hP_Sc, hβ_Sc_r]
        ring
      rw [← hdiff]
      exact (le_abs_self _).trans (ProbabilityTheory.abs_measureReal_sub_le_probTvDist P β hE₀)
    have hsub_bound : ∀ B : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
        MeasurableSet B → α_tilde.real B - Qtilde.real B ≤ ProbabilityTheory.probTvDist P β := by
      intro B hB
      have hsplit_B (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))))
          [IsFiniteMeasure μ] : μ.real B = μ.real (B ∩ S') + μ.real (B ∩ S'ᶜ) := by
        rw [← measureReal_inter_add_sdiff (s := B) hS', Set.sdiff_eq]
      have hα_sing_BS' : α_sing.real (B ∩ S') = 0 := by
        rw [measureReal_def, measure_mono_null inter_subset_right hα_sing_S', ENNReal.toReal_zero]
      have hα_ac_BS'c : α_ac.real (B ∩ S'ᶜ) = 0 := by
        rw [measureReal_def, measure_mono_null inter_subset_right hα_ac_S'c, ENNReal.toReal_zero]
      have hQ_BS'c : Qtilde.real (B ∩ S'ᶜ) = 0 := by
        rw [measureReal_def, measure_mono_null inter_subset_right hQtilde_S'c, ENNReal.toReal_zero]
      have hsing_le : α_sing.real (B ∩ S'ᶜ) ≤ P_sing.real Sᶜ := by
        calc α_sing.real (B ∩ S'ᶜ)
            ≤ α_sing.real S'ᶜ := measureReal_mono inter_subset_right
          _ = P_sing.real Sᶜ := by
              rw [show S'ᶜ = Sᶜ ×ˢ univ by ext ⟨x, y⟩; simp [S'],
                measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
      have hsplit_BS' (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))))
          [IsFiniteMeasure μ] :
          μ.real (B ∩ S') = μ.real (B ∩ S' ∩ A') + μ.real (B ∩ S' ∩ A'ᶜ) := by
        rw [← measureReal_inter_add_sdiff (s := B ∩ S') hA', Set.sdiff_eq]
      have hB2_le : α_ac.real (B ∩ S' ∩ A'ᶜ) ≤ Qtilde.real (B ∩ S' ∩ A'ᶜ) := by
        rw [measureReal_def, measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top Qtilde _) ?_
        rw [hα_ac_eq, withDensity_apply _ ((hB.inter hS').inter hA'.compl)]
        calc ∫⁻ z in B ∩ S' ∩ A'ᶜ, P.rnDeriv β z.1 ∂Qtilde
            ≤ ∫⁻ _ in B ∩ S' ∩ A'ᶜ, (1 : ℝ≥0∞) ∂Qtilde :=
                setLIntegral_mono' ((hB.inter hS').inter hA'.compl) fun z hz ↦
                  (not_le.mp (hz.2 : ¬ 1 ≤ P.rnDeriv β z.1)).le
          _ = Qtilde (B ∩ S' ∩ A'ᶜ) := setLIntegral_one _
      let D : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) :=
        (S' ∩ A') \ (B ∩ S' ∩ A')
      have hD_meas : MeasurableSet D := (hS'.inter hA').diff ((hB.inter hS').inter hA')
      have hQ_le_D : Qtilde.real D ≤ α_ac.real D := by
        rw [measureReal_def, measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top α_ac _) ?_
        rw [hα_ac_eq, withDensity_apply _ hD_meas]
        calc Qtilde D = ∫⁻ _ in D, (1 : ℝ≥0∞) ∂Qtilde := (setLIntegral_one _).symm
          _ ≤ ∫⁻ z in D, P.rnDeriv β z.1 ∂Qtilde := setLIntegral_mono' hD_meas fun z hz ↦ hz.1.2
      have hS'A'_eq (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))))
          [IsFiniteMeasure μ] :
          μ.real (S' ∩ A') = μ.real (B ∩ S' ∩ A') + μ.real D := by
        have hsub : B ∩ S' ∩ A' ⊆ S' ∩ A' := fun _ hx ↦ ⟨hx.1.2, hx.2⟩
        rw [measureReal_sdiff hsub ((hB.inter hS').inter hA')]
        ring
      have hα_ac_S'A' : α_ac.real (S' ∩ A') = P_ac.real (S ∩ A) := by
        have hpre : S' ∩ A' = Prod.fst ⁻¹' (S ∩ A) := rfl
        rw [hpre, measureReal_def, ← Measure.map_apply measurable_fst (hS.inter hA), hα_ac_map,
          measureReal_def]
      have hQtilde_S'A' : Qtilde.real (S' ∩ A') = β.real (S ∩ A) := by
        have hpre : S' ∩ A' = Prod.fst ⁻¹' (S ∩ A) := rfl
        rw [hpre, measureReal_def, ← Measure.map_apply measurable_fst (hS.inter hA), hQtilde_fst,
          measureReal_def]
      have hB1_le : α_ac.real (B ∩ S' ∩ A') - Qtilde.real (B ∩ S' ∩ A') ≤
          P_ac.real (S ∩ A) - β.real (S ∩ A) := by
        rw [← hα_ac_S'A', ← hQtilde_S'A', hS'A'_eq α_ac, hS'A'_eq Qtilde]
        linarith
      calc α_tilde.real B - Qtilde.real B
          = (α_ac.real B + α_sing.real B) - Qtilde.real B := by
              rw [measureReal_add_apply]
        _ = (α_ac.real (B ∩ S') + α_ac.real (B ∩ S'ᶜ) +
              (α_sing.real (B ∩ S') + α_sing.real (B ∩ S'ᶜ))) -
              (Qtilde.real (B ∩ S') + Qtilde.real (B ∩ S'ᶜ)) := by
              rw [hsplit_B α_ac, hsplit_B α_sing, hsplit_B Qtilde]
        _ = (α_ac.real (B ∩ S') - Qtilde.real (B ∩ S')) + α_sing.real (B ∩ S'ᶜ) := by
              rw [hα_ac_BS'c, hα_sing_BS', hQ_BS'c]; ring
        _ = ((α_ac.real (B ∩ S' ∩ A') - Qtilde.real (B ∩ S' ∩ A')) +
              (α_ac.real (B ∩ S' ∩ A'ᶜ) - Qtilde.real (B ∩ S' ∩ A'ᶜ))) +
              α_sing.real (B ∩ S'ᶜ) := by
              rw [hsplit_BS' α_ac, hsplit_BS' Qtilde]; ring
        _ ≤ (P_ac.real (S ∩ A) - β.real (S ∩ A)) + 0 + P_sing.real Sᶜ := by
              gcongr
              linarith
        _ = (P_ac.real (S ∩ A) - β.real (S ∩ A)) + P_sing.real Sᶜ := by rw [add_zero]
        _ ≤ ProbabilityTheory.probTvDist P β := hE₀_bound
    rw [ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]
      refine abs_le.mpr ⟨?_, hsub_bound B hB⟩
      have hBc := hsub_bound Bᶜ hB.compl
      rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB] at hBc
      linarith
    · simp [hB, ProbabilityTheory.probTvDist_nonneg]
  · calc ProbabilityTheory.probTvDist P β
        = ProbabilityTheory.probTvDist (α_tilde.map Prod.fst) (Qtilde.map Prod.fst) := by
            rw [hα_tilde_map, hQtilde_fst]
      _ ≤ ProbabilityTheory.probTvDist α_tilde Qtilde :=
            ProbabilityTheory.probTvDist_map_le measurable_fst α_tilde Qtilde

/-- Strong duality for augmented normalized total-variation distance: when `d ≤ n`,
`P ≪ volume`, and `Q ≪ volume`, `augTVUpper P Q = augTVLower P Q`. -/
theorem augTVUpper_eq_augTVLower {d n : ℕ} (hdn : d ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P ≪ volume) (hQ : Q ≪ volume) :
    augTVUpper P Q = augTVLower P Q := by
  refine le_antisymm ?_
    (augTVLower_le_augTVUpper P Q (stiefelDensityEmbeddings_nonempty_of_ac hdn hP))
  rw [augTVLower_def]
  refine le_csInf ((stiefelProjections_nonempty_of_le (Q := Q) hdn).image _) ?_
  rintro _ ⟨β, hβ, rfl⟩
  obtain ⟨_, V, hV, b, hmap⟩ := mem_stiefelProjections_iff.mp hβ
  obtain ⟨α, hα, htv⟩ := exists_mem_stiefelDensityEmbeddings_probTvDist_eq hdn hP hQ hV b
  dsimp only
  rw [← hmap, ← htv]
  exact augTVUpper_le_probTvDist_of_mem Q hα

/-- Attainment of the upper augmented normalized total-variation distance: when `d ≤ n`,
`P ≪ volume`, and `Q ≪ volume`, there exists `α ∈ stiefelDensityEmbeddings P n` attaining
`probTvDist α Q = augTVUpper P Q`. -/
theorem exists_mem_stiefelDensityEmbeddings_probTvDist_eq_augTVUpper {d n : ℕ} (hdn : d ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P ≪ volume) (hQ : Q ≪ volume) :
    ∃ α ∈ stiefelDensityEmbeddings P n, ProbabilityTheory.probTvDist α Q = augTVUpper P Q := by
  obtain ⟨β, hβ, htv⟩ := exists_mem_stiefelProjections_probTvDist_eq_augTVLower hdn P Q
  obtain ⟨_, V, hV, b, hmap⟩ := mem_stiefelProjections_iff.mp hβ
  obtain ⟨α, hα, htv_eq⟩ := exists_mem_stiefelDensityEmbeddings_probTvDist_eq hdn hP hQ hV b
  refine ⟨α, hα, ?_⟩
  rw [htv_eq, hmap, htv, augTVUpper_eq_augTVLower hdn P Q hP hQ]

end DualityAndUpperAttainment

end PaperLib.InformationTheory
