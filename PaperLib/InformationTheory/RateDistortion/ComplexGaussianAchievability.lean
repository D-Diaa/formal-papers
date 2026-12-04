module

public import PaperLib.InformationTheory.RateDistortion.ComplexGaussianExt

import PaperLib.InformationTheory.KullbackLeibler.GaussianMutualInfo
import PaperLib.Probability.Gaussian.ComplexEstimation.Gaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Vector Complex Gaussian Rate-Distortion: Backward Test-Channel Achievability

Backward test-channel achievability for vector proper (circularly symmetric) complex Gaussian
rate-distortion under squared Euclidean error, together with a concrete `Fin 2` achievability and
converse-sharpness witness.

## Main declarations

- `InformationTheory.complexGaussianBackwardMeasureAtLevel`,
  `InformationTheory.complexGaussianBackwardMeasure`: explicit unitary-diagonalized backward
  Gaussian test-channel couplings on `(ι → ℂ) × (ι → ℂ)`.
- `InformationTheory.fst_complexGaussianBackwardMeasureAtLevel`,
  `InformationTheory.integrable_norm_sq_sub_complexGaussianBackwardMeasureAtLevel`,
  `InformationTheory.integral_norm_sq_sub_complexGaussianBackwardMeasureAtLevel`,
  `InformationTheory.mutualInfo_complexGaussianBackwardMeasureAtLevel_zero_cov`,
  `InformationTheory.mutualInfo_complexGaussianBackwardMeasureAtLevel`,
  `InformationTheory.fst_complexGaussianBackwardMeasure`,
  `InformationTheory.integrable_norm_sq_sub_complexGaussianBackwardMeasure`,
  `InformationTheory.integral_norm_sq_sub_complexGaussianBackwardMeasure`,
  `InformationTheory.mutualInfo_complexGaussianBackwardMeasure_zero`,
  `InformationTheory.mutualInfo_complexGaussianBackwardMeasure_of_ne_zero`,
  `InformationTheory.mutualInfo_complexGaussianBackwardMeasure_le`,
  `InformationTheory.exists_properComplexGaussian_backwardChannel_achievable`,
  `InformationTheory.exists_properComplexGaussian_rateDistortion_achievable`:
  exact marginal, expected squared error, mutual information, and achievability theorems for
  `complexGaussianDistortionRate` and `complexGaussianRateDistortion`.
- `InformationTheory.exists_complexGaussianRateDistortion_witness_fin_two`:
  concrete `Fin 2` achievability and converse-sharpness witness.

## References

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Chapter 10.3 (Rate distortion for a Gaussian source and reverse water-filling).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace InformationTheory

/-! ### Section 1: Backward test-channel achievability -/

section Achievability

private lemma log_two_pos_cga : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma exists_pos_eigenvalue_of_ne_zero_cga {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hC0 : C ≠ 0) :
    ∃ i : ι, 0 < hC.isHermitian.eigenvalues i := by
  by_contra hnone; push Not at hnone
  apply hC0
  have heq : (RCLike.ofReal ∘ hC.isHermitian.eigenvalues : ι → ℂ) = 0 := by
    ext i; simp [le_antisymm (hnone i) (hC.eigenvalues_nonneg i)]
  have hspec := hC.isHermitian.spectral_theorem
  rw [heq] at hspec; simpa using hspec

private lemma klDiv_map_measurableEquiv_cga {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_map_prodCongr_cga {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (ρ : Measure (α₁ × α₂)) [IsProbabilityMeasure ρ] (e₁ : α₁ ≃ᵐ β₁) (e₂ : α₂ ≃ᵐ β₂) :
    mutualInfo (ρ.map (e₁.prodCongr e₂)) = mutualInfo ρ := by
  have hfst : (ρ.map (e₁.prodCongr e₂)).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst (e₁.prodCongr e₂).measurable]
    change ρ.map (e₁ ∘ Prod.fst) = (ρ.map Prod.fst).map e₁
    rw [Measure.map_map e₁.measurable measurable_fst]
  have hsnd : (ρ.map (e₁.prodCongr e₂)).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd (e₁.prodCongr e₂).measurable]
    change ρ.map (e₂ ∘ Prod.snd) = (ρ.map Prod.snd).map e₂
    rw [Measure.map_map e₂.measurable measurable_snd]
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  exact klDiv_map_measurableEquiv_cga ρ (ρ.fst.prod ρ.snd) (e₁.prodCongr e₂)

private def unitaryMulVecEquiv_cga {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) : (ι → ℂ) ≃ᵐ (ι → ℂ) where
  toFun z := U *ᵥ z
  invFun z := Uᴴ *ᵥ z
  left_inv z := by dsimp only; rw [Matrix.mulVec_mulVec, hU₂, Matrix.one_mulVec]
  right_inv z := by dsimp only; rw [Matrix.mulVec_mulVec, hU₁, Matrix.one_mulVec]
  measurable_toFun := (continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).measurable
  measurable_invFun := (continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).measurable

private lemma sum_norm_sq_mulVec_of_conjTranspose_mul_cga {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (z : ι → ℂ) :
    ∑ i : ι, ‖(U *ᵥ z) i‖ ^ 2 = ∑ i : ι, ‖z i‖ ^ 2 := by
  have hre (w : ι → ℂ) : ∑ i : ι, ‖w i‖ ^ 2 = (star w ⬝ᵥ w).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sq_eq_re_mul_star, mul_comm]
  have hquad : star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = star z ⬝ᵥ ((Uᴴ * U) *ᵥ z) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hre, hre, hquad, hU, Matrix.one_mulVec]

private lemma eq_prod_dirac_of_snd_eq_dirac {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure (α × β)) [IsProbabilityMeasure μ]
    {b₀ : β} (hb : μ.snd = Measure.dirac b₀) : μ = μ.fst.prod (Measure.dirac b₀) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  by_cases hb_mem : b₀ ∈ t
  · have htc : μ (s ×ˢ tᶜ) = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ (s ×ˢ tᶜ)
          ≤ μ (Set.univ ×ˢ tᶜ) := measure_mono (Set.prod_mono (Set.subset_univ s) le_rfl)
        _ = μ.snd tᶜ := by
          rw [Measure.snd_apply ht.compl]
          congr 1; ext ⟨a, b⟩; simp
        _ = (Measure.dirac b₀) tᶜ := by rw [hb]
        _ = 0 := by simp [Measure.dirac_apply' _ ht.compl, hb_mem]
    have hfst : μ (s ×ˢ t) = μ.fst s := by
      have hunion : s ×ˢ Set.univ = (s ×ˢ t) ∪ (s ×ˢ tᶜ) := by
        ext p; simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union,
          Set.mem_compl_iff]; tauto
      have hdisj : Disjoint (s ×ˢ t) (s ×ˢ tᶜ) := Set.disjoint_left.mpr fun p hp1 hp2 ↦ hp2.2 hp1.2
      rw [Measure.fst_apply hs]
      change μ (s ×ˢ t) = μ (Prod.fst ⁻¹' s)
      have hpre : (Prod.fst ⁻¹' s : Set (α × β)) = s ×ˢ (Set.univ : Set β) := by ext p; simp
      rw [hpre, hunion, measure_union hdisj (hs.prod ht.compl), htc, add_zero]
    rw [hfst, Measure.dirac_apply' b₀ ht, Set.indicator_of_mem hb_mem, Pi.one_apply, mul_one]
  · have h0 : μ (s ×ˢ t) = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ (s ×ˢ t)
          ≤ μ (Set.univ ×ˢ t) := measure_mono (Set.prod_mono (Set.subset_univ s) le_rfl)
        _ = μ.snd t := by
          rw [Measure.snd_apply ht]
          congr 1; ext ⟨a, b⟩; simp
        _ = (Measure.dirac b₀) t := by rw [hb]
        _ = 0 := by simp [Measure.dirac_apply' _ ht, hb_mem]
    rw [h0, Measure.dirac_apply' b₀ ht, Set.indicator_of_notMem hb_mem, mul_zero]

/-- Joint backward test-channel probability measure on `(ι → ℂ) × (ι → ℂ)` at water-filling
level `γ` for a positive-semidefinite covariance matrix `C` (defaulting to `Measure.dirac (0, 0)`
when `¬ C.PosSemidef`). -/
def complexGaussianBackwardMeasureAtLevel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (γ : ℝ) : Measure ((ι → ℂ) × (ι → ℂ)) :=
  @dite (Measure ((ι → ℂ) × (ι → ℂ))) C.PosSemidef (Classical.propDecidable _)
    (fun hC ↦
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal (Sum.elim
          (fun i ↦ ((max 0 (hC.isHermitian.eigenvalues i - γ) : ℝ) : ℂ))
          (fun i ↦ ((min (max 0 γ) (max 0 (hC.isHermitian.eigenvalues i)) : ℝ) : ℂ))))).map
        (fun z ↦
          ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
              (fun i ↦ z (Sum.inl i) + z (Sum.inr i)),
            (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
              (fun i ↦ z (Sum.inl i)))))
    (fun _ ↦ Measure.dirac (0, 0))

/-- Definitional unfolding of `complexGaussianBackwardMeasureAtLevel`. -/
lemma complexGaussianBackwardMeasureAtLevel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (γ : ℝ) :
    complexGaussianBackwardMeasureAtLevel C γ =
      @dite (Measure ((ι → ℂ) × (ι → ℂ))) C.PosSemidef (Classical.propDecidable _)
        (fun hC ↦
          (TauCeti.Probability.properComplexGaussianMeasure 0
            (Matrix.diagonal (Sum.elim
              (fun i ↦ ((max 0 (hC.isHermitian.eigenvalues i - γ) : ℝ) : ℂ))
              (fun i ↦ ((min (max 0 γ) (max 0 (hC.isHermitian.eigenvalues i)) : ℝ) : ℂ))))).map
            (fun z ↦
              ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
                  (fun i ↦ z (Sum.inl i) + z (Sum.inr i)),
                (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
                  (fun i ↦ z (Sum.inl i)))))
        (fun _ ↦ Measure.dirac (0, 0)) := by rfl

private lemma continuous_backwardPush {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) :
    Continuous (fun z : (ι ⊕ ι) → ℂ ↦
      (U *ᵥ (fun i ↦ z (Sum.inl i) + z (Sum.inr i)), U *ᵥ (fun i ↦ z (Sum.inl i)))) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply (Sum.inl j)).add (continuous_apply (Sum.inr j)))
  · exact continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply (Sum.inl j))

private lemma posSemidef_backwardBlockCov {ι : Type*} [DecidableEq ι]
    (eig : ι → ℝ) (γ : ℝ) :
    (Matrix.diagonal (Sum.elim
      (fun i ↦ ((max 0 (eig i - γ) : ℝ) : ℂ))
      (fun i ↦ ((min (max 0 γ) (max 0 (eig i)) : ℝ) : ℂ)))).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun s ↦ ?_
  rcases s with i | i
  · exact Complex.zero_le_real.mpr (le_max_left 0 _)
  · exact Complex.zero_le_real.mpr (le_min (le_max_left 0 _) (le_max_left 0 _))

/-- `complexGaussianBackwardMeasureAtLevel C γ` is always a probability measure. -/
instance isProbabilityMeasure_complexGaussianBackwardMeasureAtLevel {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Matrix ι ι ℂ) (γ : ℝ) :
    IsProbabilityMeasure (complexGaussianBackwardMeasureAtLevel C γ) := by
  rw [complexGaussianBackwardMeasureAtLevel_def]; split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff
      (continuous_backwardPush _).measurable.aemeasurable).mpr inferInstance
  · infer_instance

/-- First marginal of `complexGaussianBackwardMeasureAtLevel C γ` equals
`properComplexGaussianMeasure 0 C` whenever `C.PosSemidef` and `0 ≤ γ`. -/
theorem fst_complexGaussianBackwardMeasureAtLevel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) :
    (complexGaussianBackwardMeasureAtLevel C γ).fst =
      TauCeti.Probability.properComplexGaussianMeasure 0 C := by
  let eig := hC.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
  let C_big : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.diagonal (Sum.elim
    (fun i ↦ ((max 0 (eig i - γ) : ℝ) : ℂ))
    (fun i ↦ ((min (max 0 γ) (max 0 (eig i)) : ℝ) : ℂ)))
  let L_fst : Matrix ι (ι ⊕ ι) ℂ := fun i s ↦ Sum.elim (U i) (U i) s
  have hL_fst : ∀ z : (ι ⊕ ι) → ℂ,
      U *ᵥ (fun i ↦ z (Sum.inl i) + z (Sum.inr i)) = L_fst *ᵥ z := fun z ↦ by
    ext i; simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L_fst, Sum.elim_inl,
      Sum.elim_inr, mul_add, Finset.sum_add_distrib]
  have hcov : L_fst * C_big * L_fstᴴ = C := by
    have hsum_eig : ∀ k : ι,
        ((max 0 (eig k - γ) : ℝ) : ℂ) + ((min (max 0 γ) (max 0 (eig k)) : ℝ) : ℂ) =
          (eig k : ℂ) := fun k ↦ by
      rw [← Complex.ofReal_add]
      congr 1
      rw [max_eq_right hγ, max_eq_right (hC.eigenvalues_nonneg k)]
      rcases le_or_gt (eig k) γ with hle | hlt
      · rw [max_eq_left (sub_nonpos.mpr hle), min_eq_right hle, zero_add]
      · rw [max_eq_right (sub_nonneg.mpr hlt.le), min_eq_left hlt.le]; ring
    have hspec := hC.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext i j
    have hLC : ∀ (i : ι) (s : ι ⊕ ι),
        (L_fst * C_big) i s = Sum.elim
          (fun k ↦ U i k * ((max 0 (eig k - γ) : ℝ) : ℂ))
          (fun k ↦ U i k * ((min (max 0 γ) (max 0 (eig k)) : ℝ) : ℂ)) s := by
      intro i s
      rw [Matrix.mul_apply]
      rcases s with k | k <;>
        simp only [L_fst, C_big, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
    have h1 : (L_fst * C_big * L_fstᴴ) i j =
        ∑ k : ι, U i k * (eig k : ℂ) * star (U j k) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp_rw [hLC, Sum.elim_inl, Sum.elim_inr, Matrix.conjTranspose_apply]
      simp only [L_fst, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := hsum_eig k
      calc U i k * ((max 0 (eig k - γ) : ℝ) : ℂ) * star (U j k) +
            U i k * ((min (max 0 γ) (max 0 (eig k)) : ℝ) : ℂ) * star (U j k)
          = U i k * (((max 0 (eig k - γ) : ℝ) : ℂ) +
              ((min (max 0 γ) (max 0 (eig k)) : ℝ) : ℂ)) * star (U j k) := by ring
        _ = U i k * (eig k : ℂ) * star (U j k) := by rw [hk]
    have h2 : C i j = ∑ k : ι, U i k * (eig k : ℂ) * star (U j k) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change U i k * (eig k : ℂ) * (star U) k j = U i k * (eig k : ℂ) * star (U j k)
      rfl
    exact h1.trans h2.symm
  rw [complexGaussianBackwardMeasureAtLevel_def]; split_ifs
  rw [Measure.fst, Measure.map_map measurable_fst (continuous_backwardPush U).measurable]
  change (TauCeti.Probability.properComplexGaussianMeasure 0 C_big).map
      (fun z ↦ U *ᵥ (fun i ↦ z (Sum.inl i) + z (Sum.inr i))) =
    TauCeti.Probability.properComplexGaussianMeasure 0 C
  simp_rw [hL_fst]
  have hC_big : C_big.PosSemidef := posSemidef_backwardBlockCov eig γ
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : (ι ⊕ ι) → ℂ)
    hC_big L_fst 0
  change (TauCeti.Probability.properComplexGaussianMeasure 0 C_big).map (fun z ↦ L_fst *ᵥ z) =
    TauCeti.Probability.properComplexGaussianMeasure 0 C
  simpa only [Matrix.mulVec_zero, add_zero, hcov] using haff

/-- Total squared Euclidean error `‖p.1 - p.2‖²` is integrable under
`complexGaussianBackwardMeasureAtLevel C γ`. -/
theorem integrable_norm_sq_sub_complexGaussianBackwardMeasureAtLevel {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Matrix ι ι ℂ) (γ : ℝ) :
    Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2)
      (complexGaussianBackwardMeasureAtLevel C γ) := by
  rw [complexGaussianBackwardMeasureAtLevel_def]; split_ifs with hC
  · let eig := hC.isHermitian.eigenvalues
    let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
    let C_big : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.diagonal (Sum.elim
      (fun i ↦ ((max 0 (eig i - γ) : ℝ) : ℂ))
      (fun i ↦ ((min (max 0 γ) (max 0 (eig i)) : ℝ) : ℂ)))
    let P_big : Measure ((ι ⊕ ι) → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 C_big
    let g : ((ι ⊕ ι) → ℂ) → (ι → ℂ) × (ι → ℂ) :=
      fun z ↦ (U *ᵥ (fun i ↦ z (Sum.inl i) + z (Sum.inr i)), U *ᵥ (fun i ↦ z (Sum.inl i)))
    have hmeas : AEStronglyMeasurable
        (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) (P_big.map g) :=
      (continuous_finsetSum Finset.univ fun i _ ↦ (((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_snd)).norm.pow 2).aestronglyMeasurable
    change Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) (P_big.map g)
    rw [integrable_map_measure hmeas (continuous_backwardPush U).measurable.aemeasurable]
    have hU₂ : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
    have hpt : (fun z : (ι ⊕ ι) → ℂ ↦
          ∑ i : ι, ‖(U *ᵥ (fun k ↦ z (Sum.inl k) + z (Sum.inr k))) i -
            (U *ᵥ (fun k ↦ z (Sum.inl k))) i‖ ^ 2) =
        fun z ↦ ∑ i : ι, ‖z (Sum.inr i) - (0 : (ι ⊕ ι) → ℂ) (Sum.inr i)‖ ^ 2 := by
      ext z
      have hsub : ∀ i, (U *ᵥ (fun k ↦ z (Sum.inl k) + z (Sum.inr k))) i -
          (U *ᵥ (fun k ↦ z (Sum.inl k))) i = (U *ᵥ (fun k ↦ z (Sum.inr k))) i := fun i ↦ by
        rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
        congr 2; ext k; simp
      simp_rw [hsub, sum_norm_sq_mulVec_of_conjTranspose_mul_cga hU₂]
      simp only [Pi.zero_apply, sub_zero]
    change Integrable (fun z : (ι ⊕ ι) → ℂ ↦
        ∑ i : ι, ‖(U *ᵥ (fun k ↦ z (Sum.inl k) + z (Sum.inr k))) i -
          (U *ᵥ (fun k ↦ z (Sum.inl k))) i‖ ^ 2) P_big
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        0 C_big (Sum.inr i)
  · exact integrable_dirac (by norm_num)

/-- Expected squared Euclidean distortion under `complexGaussianBackwardMeasureAtLevel C γ`
equals `complexGaussianDistAtLevel hC.isHermitian.eigenvalues γ`. -/
theorem integral_norm_sq_sub_complexGaussianBackwardMeasureAtLevel {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (γ : ℝ) :
    ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2
        ∂complexGaussianBackwardMeasureAtLevel C γ =
      complexGaussianDistAtLevel hC.isHermitian.eigenvalues γ := by
  let eig := hC.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
  have hU₂ : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  let C_big : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.diagonal (Sum.elim
    (fun i ↦ ((max 0 (eig i - γ) : ℝ) : ℂ))
    (fun i ↦ ((min (max 0 γ) (max 0 (eig i)) : ℝ) : ℂ)))
  have hC_big : C_big.PosSemidef := posSemidef_backwardBlockCov eig γ
  let P_big : Measure ((ι ⊕ ι) → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 C_big
  let g : ((ι ⊕ ι) → ℂ) → (ι → ℂ) × (ι → ℂ) :=
    fun z ↦ (U *ᵥ (fun i ↦ z (Sum.inl i) + z (Sum.inr i)), U *ᵥ (fun i ↦ z (Sum.inl i)))
  have hmeas : AEStronglyMeasurable
      (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) (P_big.map g) :=
    (continuous_finsetSum Finset.univ fun i _ ↦ (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).norm.pow 2).aestronglyMeasurable
  rw [complexGaussianBackwardMeasureAtLevel_def]; split_ifs
  change ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂(P_big.map g) = _
  rw [integral_map (continuous_backwardPush U).measurable.aemeasurable hmeas]
  have hpt : (fun z : (ι ⊕ ι) → ℂ ↦
        ∑ i : ι, ‖(U *ᵥ (fun k ↦ z (Sum.inl k) + z (Sum.inr k))) i -
          (U *ᵥ (fun k ↦ z (Sum.inl k))) i‖ ^ 2) =
      fun z ↦ ∑ i : ι, ‖z (Sum.inr i) - (0 : (ι ⊕ ι) → ℂ) (Sum.inr i)‖ ^ 2 := by
    ext z
    have hsub : ∀ i, (U *ᵥ (fun k ↦ z (Sum.inl k) + z (Sum.inr k))) i -
        (U *ᵥ (fun k ↦ z (Sum.inl k))) i = (U *ᵥ (fun k ↦ z (Sum.inr k))) i := fun i ↦ by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; congr 2; ext k; simp
    simp_rw [hsub, sum_norm_sq_mulVec_of_conjTranspose_mul_cga hU₂]
    simp only [Pi.zero_apply, sub_zero]
  change ∫ z : (ι ⊕ ι) → ℂ, ∑ i : ι, ‖(U *ᵥ (fun k ↦ z (Sum.inl k) + z (Sum.inr k))) i -
      (U *ᵥ (fun k ↦ z (Sum.inl k))) i‖ ^ 2 ∂P_big = _
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 C_big
      (Sum.inr i)]
  rw [complexGaussianDistAtLevel_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC_big
    (Sum.inr i)]
  simp [C_big, eig]

private lemma indepFun_eval_diagonal_properComplex {κ₁ κ₂ τ : Type*}
    [Finite κ₁] [Finite κ₂] [Fintype τ] [DecidableEq τ] {v : τ → ℝ} (hv : ∀ t, 0 ≤ v t)
    {f₁ : κ₁ → τ} {f₂ : κ₂ → τ} (hdisj : ∀ a b, f₁ a ≠ f₂ b) :
    (fun z : τ → ℂ ↦ fun a : κ₁ ↦ z (f₁ a)) ⟂ᵢ[
      TauCeti.Probability.properComplexGaussianMeasure 0 (Matrix.diagonal fun t ↦ (v t : ℂ))]
      (fun z : τ → ℂ ↦ fun b : κ₂ ↦ z (f₂ b)) := by
  let _ : Fintype κ₁ := Fintype.ofFinite κ₁
  let _ : Fintype κ₂ := Fintype.ofFinite κ₂
  classical
  let D : Matrix τ τ ℂ := Matrix.diagonal fun t ↦ (v t : ℂ)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun t ↦ Complex.zero_le_real.mpr (hv t)
  let P : Measure (τ → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 D
  have hid : HasLaw (id : (τ → ℂ) → (τ → ℂ)) (circularComplexGaussian 0 D) P := by
    refine ⟨aemeasurable_id, ?_⟩
    rw [Measure.map_id, circularComplexGaussian_eq_properComplexGaussianMeasure]
  have hlp := memLp_of_hasLaw_circularComplexGaussian hid
  have hmean := cvecMean_of_hasLaw_circularComplexGaussian hid
  have hcov := cvecCov_of_hasLaw_circularComplexGaussian hD hid
  have hpseudo := pseudoCov_of_hasLaw_circularComplexGaussian hD hid
  have hGauss : HasGaussianLaw (fun z : τ → ℂ ↦ complexPiEquiv τ z) P :=
    hasGaussianLaw_complexPiEquiv hid
  let L : ((τ ⊕ τ) → ℝ) →L[ℝ] (((κ₁ ⊕ κ₁) → ℝ) × ((κ₂ ⊕ κ₂) → ℝ)) :=
    { toFun := fun u ↦
        (Sum.elim (fun a ↦ u (Sum.inl (f₁ a))) (fun a ↦ u (Sum.inr (f₁ a))),
         Sum.elim (fun b ↦ u (Sum.inl (f₂ b))) (fun b ↦ u (Sum.inr (f₂ b))))
      map_add' := fun _ _ ↦ Prod.ext (funext fun s ↦ by rcases s with a | a <;> rfl)
        (funext fun s ↦ by rcases s with b | b <;> rfl)
      map_smul' := fun _ _ ↦ Prod.ext (funext fun s ↦ by rcases s with a | a <;> rfl)
        (funext fun s ↦ by rcases s with b | b <;> rfl)
      cont := by
        refine Continuous.prodMk ?_ ?_
        · refine continuous_pi fun s ↦ ?_
          rcases s with a | a <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
            exact continuous_apply _
        · refine continuous_pi fun s ↦ ?_
          rcases s with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
            exact continuous_apply _ }
  have hJoint : HasGaussianLaw (fun z : τ → ℂ ↦
      (fun s : κ₁ ⊕ κ₁ ↦ complexPiEquiv κ₁ (fun a ↦ z (f₁ a)) s,
       fun t : κ₂ ⊕ κ₂ ↦ complexPiEquiv κ₂ (fun b ↦ z (f₂ b)) t)) P := by
    have heq : (fun z : τ → ℂ ↦
          (fun s : κ₁ ⊕ κ₁ ↦ complexPiEquiv κ₁ (fun a ↦ z (f₁ a)) s,
           fun t : κ₂ ⊕ κ₂ ↦ complexPiEquiv κ₂ (fun b ↦ z (f₂ b)) t)) =
        fun z ↦ L (complexPiEquiv τ z) := by
      refine funext fun z ↦ Prod.ext (funext fun s ↦ ?_) (funext fun t ↦ ?_)
      · rcases s with a | a <;> rfl
      · rcases t with b | b <;> rfl
    rw [heq]; exact hGauss.map_fun L
  have hcov0 : ∀ (a : κ₁ ⊕ κ₁) (b : κ₂ ⊕ κ₂),
      cov[fun z ↦ complexPiEquiv κ₁ (fun i ↦ z (f₁ i)) a,
        fun z ↦ complexPiEquiv κ₂ (fun j ↦ z (f₂ j)) b; P] = 0 := by
    intro a b
    have hq (i : κ₁) (j : κ₂) :
        cov[fun z : τ → ℂ ↦ (z (f₁ i)).re, fun z : τ → ℂ ↦ (z (f₂ j)).re; P] = 0 ∧
        cov[fun z : τ → ℂ ↦ (z (f₁ i)).re, fun z : τ → ℂ ↦ (z (f₂ j)).im; P] = 0 ∧
        cov[fun z : τ → ℂ ↦ (z (f₁ i)).im, fun z : τ → ℂ ↦ (z (f₂ j)).re; P] = 0 ∧
        cov[fun z : τ → ℂ ↦ (z (f₁ i)).im, fun z : τ → ℂ ↦ (z (f₂ j)).im; P] = 0 := by
      have hc : ∫ z : τ → ℂ, (z (f₁ i) - cvecMean P id (f₁ i)) *
          star (z (f₂ j) - cvecMean P id (f₂ j)) ∂P = 0 := by
        have hce : cvecCov P id (f₁ i) (f₂ j) = 0 := by
          rw [hcov]; simp [D, hdisj i j]
        simpa [cvecCrossCov_apply] using hce
      have hp : ∫ z : τ → ℂ, (z (f₁ i) - cvecMean P id (f₁ i)) *
          (z (f₂ j) - cvecMean P id (f₂ j)) ∂P = 0 := by
        rw [hmean]; simpa using hpseudo (f₁ i) (f₂ j)
      have hres := real_cov_quadrants_of_complex_eq hlp hlp (f₁ i) (f₂ j) 0 hc hp
      simpa using hres
    rcases a with i | i <;> rcases b with j | j
    · exact (hq i j).1
    · exact (hq i j).2.1
    · exact (hq i j).2.2.1
    · exact (hq i j).2.2.2
  have hind_real := HasGaussianLaw.indepFun_of_covariance_eval hJoint hcov0
  have h1 : (fun z : τ → ℂ ↦ fun a : κ₁ ↦ z (f₁ a)) =
      (complexPiMeasurableEquiv κ₁).symm ∘ (fun z ↦ complexPiEquiv κ₁ (fun a ↦ z (f₁ a))) :=
    funext fun _ ↦ rfl
  have h2 : (fun z : τ → ℂ ↦ fun b : κ₂ ↦ z (f₂ b)) =
      (complexPiMeasurableEquiv κ₂).symm ∘ (fun z ↦ complexPiEquiv κ₂ (fun b ↦ z (f₂ b))) :=
    funext fun _ ↦ rfl
  rw [h1, h2]
  exact hind_real.comp (complexPiMeasurableEquiv κ₁).symm.measurable
    (complexPiMeasurableEquiv κ₂).symm.measurable

private lemma map_prod_swapMid_eq {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
        (fun p : (α₁ × α₂) × (β₁ × β₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  let e : ((α₁ × α₂) × (β₁ × β₂)) ≃ᵐ ((α₁ × β₁) × (α₂ × β₂)) :=
    { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      measurable_invFun :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
  change ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map e = _
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply e.measurable (hs.prod ht)]
  have hind_s : Measurable (fun q : α₁ × β₁ ↦ s.indicator (1 : α₁ × β₁ → ℝ≥0∞) q) :=
    measurable_const.indicator hs
  have hind_t : Measurable (fun q : α₂ × β₂ ↦ t.indicator (1 : α₂ × β₂ → ℝ≥0∞) q) :=
    measurable_const.indicator ht
  have hpre : (e ⁻¹' (s ×ˢ t)).indicator (1 : (α₁ × α₂) × (β₁ × β₂) → ℝ≥0∞) =
      fun p ↦ s.indicator 1 (p.1.1, p.2.1) * t.indicator 1 (p.1.2, p.2.2) := by
    ext p
    by_cases hp1 : (p.1.1, p.2.1) ∈ s <;> by_cases hp2 : (p.1.2, p.2.2) ∈ t <;>
      simp [e, hp1, hp2]
  have hmeas_prod : Measurable (fun p : (α₁ × α₂) × (β₁ × β₂) ↦
      s.indicator (1 : α₁ × β₁ → ℝ≥0∞) (p.1.1, p.2.1) *
        t.indicator (1 : α₂ × β₂ → ℝ≥0∞) (p.1.2, p.2.2)) :=
    (hind_s.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).mul
      (hind_t.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))
  rw [← lintegral_indicator_one ((hs.prod ht).preimage e.measurable), hpre,
    lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner (x : α₁ × α₂) :
      ∫⁻ y : β₁ × β₂, s.indicator (1 : α₁ × β₁ → ℝ≥0∞) (x.1, y.1) *
          t.indicator (1 : α₂ × β₂ → ℝ≥0∞) (x.2, y.2) ∂(ν₁.prod ν₂) =
        (∫⁻ y₁ : β₁, s.indicator (1 : α₁ × β₁ → ℝ≥0∞) (x.1, y₁) ∂ν₁) *
          (∫⁻ y₂ : β₂, t.indicator (1 : α₂ × β₂ → ℝ≥0∞) (x.2, y₂) ∂ν₂) :=
    lintegral_prod_mul (hind_s.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (hind_t.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [hinner]
  have hm₁ : Measurable (fun x₁ : α₁ ↦
      ∫⁻ y₁ : β₁, s.indicator (1 : α₁ × β₁ → ℝ≥0∞) (x₁, y₁) ∂ν₁) :=
    Measurable.lintegral_prod_right' hind_s
  have hm₂ : Measurable (fun x₂ : α₂ ↦
      ∫⁻ y₂ : β₂, t.indicator (1 : α₂ × β₂ → ℝ≥0∞) (x₂, y₂) ∂ν₂) :=
    Measurable.lintegral_prod_right' hind_t
  rw [lintegral_prod_mul hm₁.aemeasurable hm₂.aemeasurable,
    ← lintegral_prod _ hind_s.aemeasurable, ← lintegral_prod _ hind_t.aemeasurable,
    lintegral_indicator_one hs, lintegral_indicator_one ht]

/-- Mutual information of `complexGaussianBackwardMeasureAtLevel 0 γ` vanishes for `0 ≤ γ`. -/
theorem mutualInfo_complexGaussianBackwardMeasureAtLevel_zero_cov {ι : Type*} [Fintype ι]
    [DecidableEq ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    mutualInfo (complexGaussianBackwardMeasureAtLevel (0 : Matrix ι ι ℂ) γ) = 0 := by
  have hC : (0 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.zero
  have heig : ∀ i : ι, hC.isHermitian.eigenvalues i = 0 := fun i ↦ by
    simpa using (Matrix.PosSemidef.zero (n := ι) (R := ℂ)).isHermitian.eigenvalues_eq i
  have hC_big : (Matrix.diagonal (Sum.elim
      (fun i : ι ↦ ((max 0 (hC.isHermitian.eigenvalues i - γ) : ℝ) : ℂ))
      (fun i : ι ↦ ((min (max 0 γ) (max 0 (hC.isHermitian.eigenvalues i)) : ℝ) : ℂ)))) = 0 := by
    ext s t; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hst
    · rcases s with i | i <;> simp [heig i, hγ]
    · rfl
  rw [complexGaussianBackwardMeasureAtLevel_def]; split_ifs
  rw [hC_big, TauCeti.Probability.properComplexGaussianMeasure_zero,
    Measure.map_dirac' (continuous_backwardPush _).measurable]
  let z₀ : (ι → ℂ) × (ι → ℂ) := (0, 0)
  have h0 : ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
        (fun i ↦ (0 : (ι ⊕ ι) → ℂ) (Sum.inl i) + (0 : (ι ⊕ ι) → ℂ) (Sum.inr i)),
      (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
        (fun i ↦ (0 : (ι ⊕ ι) → ℂ) (Sum.inl i))) = z₀ :=
    Prod.ext (by ext i; simp [Matrix.mulVec, z₀]) (by ext i; simp [Matrix.mulVec, z₀])
  have hsnd : (Measure.dirac z₀).snd = Measure.dirac (0 : ι → ℂ) := by
    rw [Measure.snd, Measure.map_dirac' measurable_snd]
  have hprod := eq_prod_dirac_of_snd_eq_dirac (Measure.dirac z₀) hsnd
  rw [h0, mutualInfo_def, hsnd, ← hprod, klDiv_self]

/-- **Exact mutual information of the level-`γ` backward test channel**: for any `C.PosSemidef`
and `0 < γ`, `mutualInfo (complexGaussianBackwardMeasureAtLevel C γ)` equals
`ENNReal.ofReal (complexGaussianRateAtLevel hC.isHermitian.eigenvalues γ * Real.log 2)`. -/
theorem mutualInfo_complexGaussianBackwardMeasureAtLevel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    mutualInfo (complexGaussianBackwardMeasureAtLevel C γ) =
      ENNReal.ofReal (complexGaussianRateAtLevel hC.isHermitian.eigenvalues γ * Real.log 2) := by
  let eig := hC.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
  have hU₁ : U * Uᴴ = 1 := Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  have hU₂ : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  let eU := unitaryMulVecEquiv_cga U hU₁ hU₂
  let v : (ι ⊕ ι) → ℝ := Sum.elim (fun i ↦ max 0 (eig i - γ))
    (fun i ↦ min (max 0 γ) (max 0 (eig i)))
  have hv_nn : ∀ s, 0 ≤ v s := fun s ↦ by
    rcases s with i | i
    · exact le_max_left 0 _
    · exact le_min (le_max_left 0 _) (le_max_left 0 _)
  let C_big : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.diagonal fun s ↦ (v s : ℂ)
  have hC_big : C_big.PosSemidef := Matrix.PosSemidef.diagonal fun s ↦
    Complex.zero_le_real.mpr (hv_nn s)
  let P_big : Measure ((ι ⊕ ι) → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 C_big
  let g0 : ((ι ⊕ ι) → ℂ) → (ι → ℂ) × (ι → ℂ) :=
    fun z ↦ (fun i ↦ z (Sum.inl i) + z (Sum.inr i), fun i ↦ z (Sum.inl i))
  have hg0_cont : Continuous g0 := Continuous.prodMk
    (continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).add (continuous_apply (Sum.inr i)))
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i))
  let ρ₀ : Measure ((ι → ℂ) × (ι → ℂ)) := P_big.map g0
  have h_eq_map : complexGaussianBackwardMeasureAtLevel C γ = ρ₀.map (eU.prodCongr eU) := by
    rw [complexGaussianBackwardMeasureAtLevel_def]; split_ifs
    have hC_big_eq : Matrix.diagonal (Sum.elim
        (fun i ↦ ((max 0 (eig i - γ) : ℝ) : ℂ))
        (fun i ↦ ((min (max 0 γ) (max 0 (eig i)) : ℝ) : ℂ))) = C_big := by
      ext s t; simp only [C_big, Matrix.diagonal_apply, v]
      split_ifs with h
      · subst h; rcases s with i | i <;> rfl
      · rfl
    dsimp only [ρ₀, P_big]
    rw [hC_big_eq, Measure.map_map (eU.prodCongr eU).measurable hg0_cont.measurable]
    rfl
  rw [h_eq_map, mutualInfo_map_prodCongr_cga ρ₀ eU eU]
  let S : Type _ := {i : ι // γ < eig i}
  let T : Type _ := {i : ι // ¬ γ < eig i}
  by_cases hS : IsEmpty S
  · have hle : ∀ i : ι, eig i ≤ γ := fun i ↦ by
      by_contra hlt; push Not at hlt; exact hS.false ⟨i, hlt⟩
    have hrate0 : complexGaussianRateAtLevel eig γ = 0 :=
      complexGaussianRateAtLevel_eq_zero_of_le hγ hle
    have hsnd0 : ρ₀.snd = Measure.dirac 0 := by
      rw [Measure.snd, Measure.map_map measurable_snd hg0_cont.measurable]
      change P_big.map (fun z ↦ z ∘ Sum.inl) = Measure.dirac 0
      rw [TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 hC_big Sum.inl]
      have hsub0 : C_big.submatrix Sum.inl Sum.inl = 0 := by
        ext i j
        simp only [Matrix.submatrix_apply, C_big, Matrix.diagonal_apply, Sum.inl.injEq, v,
          Sum.elim_inl, Matrix.zero_apply]
        split_ifs
        · simp [max_eq_left (sub_nonpos.mpr (hle i))]
        · rfl
      rw [hsub0, TauCeti.Probability.properComplexGaussianMeasure_zero]; rfl
    have hprod : ρ₀ = ρ₀.fst.prod ρ₀.snd := by
      rw [hsnd0]; exact eq_prod_dirac_of_snd_eq_dirac ρ₀ hsnd0
    rw [hrate0, zero_mul, ENNReal.ofReal_zero, mutualInfo_def, ← hprod, klDiv_self]
  · classical
    let eSplit : (ι → ℂ) ≃ᵐ ((S → ℂ) × (T → ℂ)) :=
      { toFun := fun z ↦ (fun i ↦ z i.1, fun j ↦ z j.1)
        invFun := fun q i ↦ if h : γ < eig i then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩
        left_inv := fun z ↦ funext fun i ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun q ↦ Prod.ext (funext fun i ↦ by simp [i.2])
          (funext fun j ↦ by simp [j.2])
        measurable_toFun := Measurable.prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
        measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
          change Measurable fun x : (S → ℂ) × (T → ℂ) ↦
            if h : γ < eig i then x.1 ⟨i, h⟩ else x.2 ⟨i, h⟩
          split_ifs with hi
          · exact (measurable_pi_apply (⟨i, hi⟩ : S)).comp measurable_fst
          · exact (measurable_pi_apply (⟨i, hi⟩ : T)).comp measurable_snd }
    let eSwap : (((S → ℂ) × (T → ℂ)) × ((S → ℂ) × (T → ℂ))) ≃ᵐ
        (((S → ℂ) × (S → ℂ)) × ((T → ℂ) × (T → ℂ))) :=
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun _ ↦ Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)
        right_inv := fun _ ↦ Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)
        measurable_toFun :=
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
        measurable_invFun :=
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
    let gS : ((ι ⊕ ι) → ℂ) → (S → ℂ) × (S → ℂ) :=
      fun z ↦ (fun i ↦ z (Sum.inl i.1) + z (Sum.inr i.1), fun i ↦ z (Sum.inl i.1))
    let gT : ((ι ⊕ ι) → ℂ) → (T → ℂ) × (T → ℂ) :=
      fun z ↦ (fun j ↦ z (Sum.inl j.1) + z (Sum.inr j.1), fun j ↦ z (Sum.inl j.1))
    have hgS_meas : Measurable gS := Measurable.prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).add (measurable_pi_apply _))
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    have hgT_meas : Measurable gT := Measurable.prodMk
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).add (measurable_pi_apply _))
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
    let μS : Measure ((S → ℂ) × (S → ℂ)) := P_big.map gS
    let μT : Measure ((T → ℂ) × (T → ℂ)) := P_big.map gT
    have hind_ST_raw : (fun z : (ι ⊕ ι) → ℂ ↦ fun s : S ⊕ S ↦
          z (Sum.map Subtype.val Subtype.val s)) ⟂ᵢ[P_big]
        (fun z : (ι ⊕ ι) → ℂ ↦ fun t : T ⊕ T ↦
          z (Sum.map Subtype.val Subtype.val t)) := by
      refine indepFun_eval_diagonal_properComplex hv_nn fun a b ↦ ?_
      rcases a with i | i <;> rcases b with j | j <;> simp only [Sum.map_inl, Sum.map_inr, ne_eq,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true]
      · exact fun h ↦ j.2 (h ▸ i.2)
      · exact fun h ↦ j.2 (h ▸ i.2)
    have hcomp_S : gS = (fun u : (S ⊕ S) → ℂ ↦
          (fun i ↦ u (Sum.inl i) + u (Sum.inr i), fun i ↦ u (Sum.inl i))) ∘
        (fun z (s : S ⊕ S) ↦ z (Sum.map Subtype.val Subtype.val s)) := rfl
    have hcomp_T : gT = (fun v : (T ⊕ T) → ℂ ↦
          (fun j ↦ v (Sum.inl j) + v (Sum.inr j), fun j ↦ v (Sum.inl j))) ∘
        (fun z (t : T ⊕ T) ↦ z (Sum.map Subtype.val Subtype.val t)) := rfl
    have h_mS : Measurable (fun u : (S ⊕ S) → ℂ ↦
        (fun i ↦ u (Sum.inl i) + u (Sum.inr i), fun i ↦ u (Sum.inl i))) :=
      Measurable.prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).add (measurable_pi_apply _))
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    have h_mT : Measurable (fun v : (T ⊕ T) → ℂ ↦
        (fun j ↦ v (Sum.inl j) + v (Sum.inr j), fun j ↦ v (Sum.inl j))) :=
      Measurable.prodMk
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).add (measurable_pi_apply _))
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
    have hind_ST : gS ⟂ᵢ[P_big] gT := by rw [hcomp_S, hcomp_T]; exact hind_ST_raw.comp h_mS h_mT
    have hind_fst : (Prod.fst ∘ gS) ⟂ᵢ[P_big] (Prod.fst ∘ gT) :=
      hind_ST.comp measurable_fst measurable_fst
    have hind_snd : (Prod.snd ∘ gS) ⟂ᵢ[P_big] (Prod.snd ∘ gT) :=
      hind_ST.comp measurable_snd measurable_snd
    let ρ₁ := ρ₀.map (eSplit.prodCongr eSplit)
    have hρ₁_eq : ρ₁.map eSwap = μS.prod μT := by
      have h1 : ρ₁.map eSwap = P_big.map (fun z ↦ (gS z, gT z)) := by
        dsimp only [ρ₁, ρ₀]
        rw [Measure.map_map (eSplit.prodCongr eSplit).measurable hg0_cont.measurable,
          Measure.map_map eSwap.measurable
            ((eSplit.prodCongr eSplit).measurable.comp hg0_cont.measurable)]
        rfl
      rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hgS_meas.aemeasurable
        hgT_meas.aemeasurable).mp hind_ST]
    have hρ₁_fst : ρ₁.fst = μS.fst.prod μT.fst := by
      have h1 : ρ₁.fst = P_big.map (fun z ↦ ((Prod.fst ∘ gS) z, (Prod.fst ∘ gT) z)) := by
        dsimp only [ρ₁, ρ₀]
        rw [Measure.fst, Measure.map_map (eSplit.prodCongr eSplit).measurable hg0_cont.measurable,
          Measure.map_map measurable_fst ((eSplit.prodCongr eSplit).measurable.comp
            hg0_cont.measurable)]
        rfl
      have h2 : μS.fst = P_big.map (Prod.fst ∘ gS) := by
        dsimp only [μS]; rw [Measure.fst, Measure.map_map measurable_fst hgS_meas]
      have h3 : μT.fst = P_big.map (Prod.fst ∘ gT) := by
        dsimp only [μT]; rw [Measure.fst, Measure.map_map measurable_fst hgT_meas]
      rw [h1, h2, h3]
      exact (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_fst.comp hgS_meas).aemeasurable
        (measurable_fst.comp hgT_meas).aemeasurable).mp hind_fst
    have hρ₁_snd : ρ₁.snd = μS.snd.prod μT.snd := by
      have h1 : ρ₁.snd = P_big.map (fun z ↦ ((Prod.snd ∘ gS) z, (Prod.snd ∘ gT) z)) := by
        dsimp only [ρ₁, ρ₀]
        rw [Measure.snd, Measure.map_map (eSplit.prodCongr eSplit).measurable hg0_cont.measurable,
          Measure.map_map measurable_snd ((eSplit.prodCongr eSplit).measurable.comp
            hg0_cont.measurable)]
        rfl
      have h2 : μS.snd = P_big.map (Prod.snd ∘ gS) := by
        dsimp only [μS]; rw [Measure.snd, Measure.map_map measurable_snd hgS_meas]
      have h3 : μT.snd = P_big.map (Prod.snd ∘ gT) := by
        dsimp only [μT]; rw [Measure.snd, Measure.map_map measurable_snd hgT_meas]
      rw [h1, h2, h3]
      exact (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_snd.comp hgS_meas).aemeasurable
        (measurable_snd.comp hgT_meas).aemeasurable).mp hind_snd
    have hmi_split : mutualInfo ρ₀ = mutualInfo μS + mutualInfo μT := by
      rw [← mutualInfo_map_prodCongr_cga ρ₀ eSplit eSplit]
      change mutualInfo ρ₁ = _
      have heSwap_fn : ⇑eSwap =
          fun p : ((S → ℂ) × (T → ℂ)) × ((S → ℂ) × (T → ℂ)) ↦
            ((p.1.1, p.2.1), (p.1.2, p.2.2)) := rfl
      rw [mutualInfo_def, ← klDiv_map_measurableEquiv_cga ρ₁ (ρ₁.fst.prod ρ₁.snd) eSwap,
        hρ₁_eq, hρ₁_fst, hρ₁_snd, heSwap_fn, map_prod_swapMid_eq, TauCeti.klDiv_prod_prod,
        ← mutualInfo_def, ← mutualInfo_def]
    have hμT_zero : mutualInfo μT = 0 := by
      have hμT_snd : μT.snd = Measure.dirac 0 := by
        rw [Measure.snd, Measure.map_map measurable_snd hgT_meas]
        change P_big.map (fun z ↦ z ∘ (Sum.inl ∘ (Subtype.val : T → ι))) = Measure.dirac 0
        rw [TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 hC_big
          (Sum.inl ∘ (Subtype.val : T → ι))]
        have hsub0 : C_big.submatrix (Sum.inl ∘ (Subtype.val : T → ι))
            (Sum.inl ∘ (Subtype.val : T → ι)) = (0 : Matrix T T ℂ) := by
          ext i j
          simp only [Matrix.submatrix_apply, Function.comp_apply, C_big, Matrix.diagonal_apply,
            Matrix.zero_apply, v, Sum.elim_inl]
          split_ifs
          · simp [max_eq_left (sub_nonpos.mpr (not_lt.mp i.2))]
          · rfl
        rw [hsub0, TauCeti.Probability.properComplexGaussianMeasure_zero]; rfl
      have hprodT : μT = μT.fst.prod μT.snd := by
        rw [hμT_snd]; exact eq_prod_dirac_of_snd_eq_dirac μT hμT_snd
      rw [mutualInfo_def, ← hprodT, klDiv_self]
    have hμS_val :
        mutualInfo μS = ENNReal.ofReal (complexGaussianRateAtLevel eig γ * Real.log 2) := by
      let wHatS : ((ι ⊕ ι) → ℂ) → (S → ℂ) := fun z i ↦ z (Sum.inl i.1)
      let qS : ((ι ⊕ ι) → ℂ) → (S → ℂ) := fun z i ↦ z (Sum.inr i.1)
      have hwHatS_meas : Measurable wHatS := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have hqS_meas : Measurable qS := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have hsum_meas : Measurable (fun z ↦ wHatS z + qS z) := hwHatS_meas.add hqS_meas
      have hind_wq : wHatS ⟂ᵢ[P_big] qS :=
        indepFun_eval_diagonal_properComplex hv_nn (f₁ := Sum.inl ∘ Subtype.val)
          (f₂ := Sum.inr ∘ Subtype.val) fun a b ↦ Sum.inl_ne_inr
      let C_hatS : Matrix S S ℂ := Matrix.diagonal fun i : S ↦ ((eig i.1 - γ : ℝ) : ℂ)
      let C_QS : Matrix S S ℂ := Matrix.diagonal fun _ : S ↦ (γ : ℂ)
      have hC_hatS_psd : C_hatS.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦
        Complex.zero_le_real.mpr (sub_nonneg.mpr i.2.le)
      have hC_QS_pd : C_QS.PosDef := Matrix.PosDef.diagonal fun _ ↦
        Complex.zero_lt_real.mpr hγ
      have hwHatS_law : HasLaw wHatS (TauCeti.Probability.properComplexGaussianMeasure 0 C_hatS)
          P_big := by
        refine ⟨hwHatS_meas.aemeasurable, ?_⟩
        change P_big.map (fun z ↦ z ∘ (Sum.inl ∘ Subtype.val)) = _
        rw [TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 hC_big
          (Sum.inl ∘ Subtype.val)]
        congr 1; ext i j
        simp only [Matrix.submatrix_apply, Function.comp_apply, C_big, v, Sum.elim_inl,
          Matrix.diagonal_apply, Sum.inl.injEq, Subtype.coe_inj, C_hatS]
        split_ifs with hij
        · rw [max_eq_right (sub_nonneg.mpr i.2.le)]
        · rfl
      have hqS_law : HasLaw qS (TauCeti.Probability.properComplexGaussianMeasure 0 C_QS)
          P_big := by
        refine ⟨hqS_meas.aemeasurable, ?_⟩
        change P_big.map (fun z ↦ z ∘ (Sum.inr ∘ Subtype.val)) = _
        rw [TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 hC_big
          (Sum.inr ∘ Subtype.val)]
        congr 1; ext i j
        simp only [Matrix.submatrix_apply, Function.comp_apply, C_big, v, Sum.elim_inr,
          Matrix.diagonal_apply, Sum.inr.injEq, Subtype.coe_inj, C_QS]
        split_ifs with hij
        · rw [max_eq_right hγ.le, max_eq_right (hγ.trans i.2).le, min_eq_left i.2.le]
        · rfl
      let eReal : (S → ℂ) ≃ᵐ EuclideanSpace ℝ (S ⊕ S) :=
        (TauCeti.complexToRealEuclidean S).toHomeomorph.toMeasurableEquiv
      have heReal_add : ∀ a b : S → ℂ, eReal (a + b) = eReal a + eReal b := fun a b ↦
        (TauCeti.complexToRealEuclidean S).map_add a b
      have hwHatS_real : HasLaw (eReal ∘ wHatS) (multivariateGaussian 0
          (TauCeti.Probability.complexGaussianRealCovariance C_hatS)) P_big := by
        have h := hwHatS_law.complexToRealEuclidean_properComplexGaussianMeasure
        change HasLaw (fun ω ↦ TauCeti.complexToRealEuclidean S (wHatS ω)) _ P_big
        simpa only [map_zero] using h
      have hqS_real : HasLaw (eReal ∘ qS) (multivariateGaussian 0
          (TauCeti.Probability.complexGaussianRealCovariance C_QS)) P_big := by
        have h := hqS_law.complexToRealEuclidean_properComplexGaussianMeasure
        change HasLaw (fun ω ↦ TauCeti.complexToRealEuclidean S (qS ω)) _ P_big
        simpa only [map_zero] using h
      have hind_real : (eReal ∘ wHatS) ⟂ᵢ[P_big] (eReal ∘ qS) :=
        hind_wq.comp eReal.measurable eReal.measurable
      have hSX : (TauCeti.Probability.complexGaussianRealCovariance C_hatS).PosSemidef :=
        (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).mpr hC_hatS_psd
      have hSN : (TauCeti.Probability.complexGaussianRealCovariance C_QS).PosDef :=
        (TauCeti.Probability.posDef_complexGaussianRealCovariance_iff _).mpr hC_QS_pd
      have hmi_swap : mutualInfo μS = mutualInfoRV wHatS (fun z ↦ wHatS z + qS z) P_big := by
        have hswap : μS = (P_big.map fun z ↦ (wHatS z, wHatS z + qS z)).map Prod.swap := by
          rw [Measure.map_map measurable_swap (hwHatS_meas.prodMk hsum_meas)]
          rfl
        rw [mutualInfoRV_def, hswap, mutualInfo_swap]
      have hmi_real : mutualInfoRV wHatS (fun z ↦ wHatS z + qS z) P_big =
          mutualInfoRV (eReal ∘ wHatS) (fun z ↦ (eReal ∘ wHatS) z + (eReal ∘ qS) z) P_big := by
        have h1 : P_big.map (fun z ↦ ((eReal ∘ wHatS) z, (eReal ∘ wHatS) z + (eReal ∘ qS) z)) =
            (P_big.map (fun z ↦ (wHatS z, wHatS z + qS z))).map (eReal.prodCongr eReal) := by
          rw [Measure.map_map (eReal.prodCongr eReal).measurable (hwHatS_meas.prodMk hsum_meas)]
          congr 1; funext z; exact Prod.ext rfl (heReal_add _ _).symm
        rw [mutualInfoRV_def, mutualInfoRV_def, h1, mutualInfo_map_prodCongr_cga]
      have hmi_gmi := mutualInfoRV_add_multivariateGaussian hSX hSN hwHatS_real hqS_real hind_real
      have hcov_diag (w : S → ℝ) :
          TauCeti.Probability.complexGaussianRealCovariance
              (Matrix.diagonal fun i : S ↦ (w i : ℂ)) =
            Matrix.diagonal (Sum.elim (fun i ↦ w i / 2) (fun i ↦ w i / 2)) := by
        ext (i | i) (j | j) <;>
          simp only [TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
            TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
            TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
            TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
            Matrix.diagonal_apply, Sum.inl.injEq, Sum.inr.injEq,
            Sum.elim_inl, Sum.elim_inr] <;>
          split_ifs with h <;> simp_all [div_eq_mul_inv]
      have hcov_sum : TauCeti.Probability.complexGaussianRealCovariance C_hatS +
            TauCeti.Probability.complexGaussianRealCovariance C_QS =
          TauCeti.Probability.complexGaussianRealCovariance
            (Matrix.diagonal fun i : S ↦ (eig i.1 : ℂ)) := by
        ext (i | i) (j | j) <;>
          simp only [Matrix.add_apply, TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
            TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
            TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
            TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
            C_hatS, C_QS, Matrix.diagonal_apply] <;>
          split_ifs <;> simp <;> ring
      have hdet_diag (w : S → ℝ) :
          (TauCeti.Probability.complexGaussianRealCovariance
              (Matrix.diagonal fun i : S ↦ (w i : ℂ))).det =
            (∏ i : S, w i / 2) ^ 2 := by
        rw [hcov_diag w, Matrix.det_diagonal, Fintype.prod_sum_type]
        simp [sq]
      have hdet_ratio :
          ((TauCeti.Probability.complexGaussianRealCovariance C_hatS +
                TauCeti.Probability.complexGaussianRealCovariance C_QS).det /
              (TauCeti.Probability.complexGaussianRealCovariance C_QS).det) =
            (∏ i : S, eig i.1 / γ) ^ 2 := by
        rw [hcov_sum, hdet_diag (fun i : S ↦ eig i.1), hdet_diag (fun _ : S ↦ γ),
          ← div_pow, ← Finset.prod_div_distrib]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by field_simp
      have hlog_eq : (1 / 2 : ℝ) * Real.log
            ((TauCeti.Probability.complexGaussianRealCovariance C_hatS +
                TauCeti.Probability.complexGaussianRealCovariance C_QS).det /
              (TauCeti.Probability.complexGaussianRealCovariance C_QS).det) =
          complexGaussianRateAtLevel eig γ * Real.log 2 := by
        rw [hdet_ratio, Real.log_pow,
          Real.log_prod fun i _ ↦ (div_pos (hγ.trans i.2) hγ).ne']
        have hrate : complexGaussianRateAtLevel eig γ * Real.log 2 =
            ∑ i : S, Real.log (eig i.1 / γ) := by
          rw [complexGaussianRateAtLevel_apply_of_pos eig hγ, Finset.sum_mul]
          have hterm (i : ι) :
              (if 0 < eig i then max 0 (Real.logb 2 (eig i / γ)) else 0) * Real.log 2 =
                if γ < eig i then Real.log (eig i / γ) else 0 := by
            by_cases hlt : γ < eig i
            · have hi0 := hγ.trans hlt
              have hpos_log := Real.log_pos ((one_lt_div hγ).mpr hlt)
              simp only [hi0, hlt, ↓reduceIte, Real.logb,
                max_eq_right (div_nonneg hpos_log.le log_two_pos_cga.le),
                div_mul_cancel₀ _ log_two_pos_cga.ne']
            · have hle := not_lt.mp hlt
              by_cases hi0 : 0 < eig i
              · have hnp := Real.logb_nonpos one_lt_two (div_pos hi0 hγ).le
                  ((div_le_one hγ).mpr hle)
                simp [hi0, hlt, max_eq_left hnp]
              · simp [hi0, hlt]
          simp_rw [hterm, ← Finset.sum_filter]
          rw [← Finset.sum_subtype (Finset.univ.filter fun i : ι ↦ γ < eig i)
            (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
            (fun i ↦ Real.log (eig i / γ))]
        rw [hrate]; push_cast; ring
      rw [hmi_swap, hmi_real, hmi_gmi, hlog_eq]
    rw [hmi_split, hμT_zero, add_zero, hμS_val]

/-- Joint backward test-channel probability measure on `(ι → ℂ) × (ι → ℂ)` at rate `R`
(in bits) for a positive-semidefinite covariance matrix `C`. -/
def complexGaussianBackwardMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (R : ℝ) : Measure ((ι → ℂ) × (ι → ℂ)) :=
  @dite (Measure ((ι → ℂ) × (ι → ℂ))) C.PosSemidef (Classical.propDecidable _)
    (fun hC ↦
      complexGaussianBackwardMeasureAtLevel C
        (complexGaussianWaterLevel hC.isHermitian.eigenvalues R))
    (fun _ ↦ Measure.dirac (0, 0))

/-- Definitional unfolding of `complexGaussianBackwardMeasure`. -/
lemma complexGaussianBackwardMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (R : ℝ) :
    complexGaussianBackwardMeasure C R =
      @dite (Measure ((ι → ℂ) × (ι → ℂ))) C.PosSemidef (Classical.propDecidable _)
        (fun hC ↦
          complexGaussianBackwardMeasureAtLevel C
            (complexGaussianWaterLevel hC.isHermitian.eigenvalues R))
        (fun _ ↦ Measure.dirac (0, 0)) := by rfl

/-- `complexGaussianBackwardMeasure C R` is always a probability measure. -/
instance isProbabilityMeasure_complexGaussianBackwardMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Matrix ι ι ℂ) (R : ℝ) :
    IsProbabilityMeasure (complexGaussianBackwardMeasure C R) := by
  rw [complexGaussianBackwardMeasure_def]; split_ifs <;> infer_instance

/-- First marginal of `complexGaussianBackwardMeasure C R` equals
`properComplexGaussianMeasure 0 C` whenever `C.PosSemidef`. -/
theorem fst_complexGaussianBackwardMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (R : ℝ) :
    (complexGaussianBackwardMeasure C R).fst =
      TauCeti.Probability.properComplexGaussianMeasure 0 C := by
  rw [complexGaussianBackwardMeasure_def]; split_ifs
  exact fst_complexGaussianBackwardMeasureAtLevel hC
    (complexGaussianWaterLevel_nonneg hC.isHermitian.eigenvalues R)

/-- Total squared Euclidean error `‖p.1 - p.2‖²` is integrable under
`complexGaussianBackwardMeasure C R`. -/
theorem integrable_norm_sq_sub_complexGaussianBackwardMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Matrix ι ι ℂ) (R : ℝ) :
    Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2)
      (complexGaussianBackwardMeasure C R) := by
  rw [complexGaussianBackwardMeasure_def]; split_ifs
  · exact integrable_norm_sq_sub_complexGaussianBackwardMeasureAtLevel C _
  · exact integrable_dirac (by norm_num)

/-- Expected squared Euclidean distortion under `complexGaussianBackwardMeasure C R` equals
`complexGaussianDistortionRate C R`. -/
theorem integral_norm_sq_sub_complexGaussianBackwardMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (R : ℝ) :
    ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2
        ∂complexGaussianBackwardMeasure C R =
      complexGaussianDistortionRate C R := by
  rw [complexGaussianBackwardMeasure_def]; split_ifs
  rw [integral_norm_sq_sub_complexGaussianBackwardMeasureAtLevel hC,
    complexGaussianDistortionRate_of_posSemidef hC, complexGaussianDistortionRateFromEig_def]

/-- Mutual information of `complexGaussianBackwardMeasure 0 R` vanishes for every `R`. -/
theorem mutualInfo_complexGaussianBackwardMeasure_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℝ) :
    mutualInfo (complexGaussianBackwardMeasure (0 : Matrix ι ι ℂ) R) = 0 := by
  rw [complexGaussianBackwardMeasure_def]
  split_ifs with h0
  · exact mutualInfo_complexGaussianBackwardMeasureAtLevel_zero_cov
      (complexGaussianWaterLevel_nonneg _ R)
  · exact False.elim (h0 Matrix.PosSemidef.zero)

/-- When `C.PosSemidef`, `C ≠ 0`, and `0 ≤ R`, `complexGaussianBackwardMeasure C R` attains
exact mutual information `ENNReal.ofReal (R * Real.log 2)`. -/
theorem mutualInfo_complexGaussianBackwardMeasure_of_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hC0 : C ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    mutualInfo (complexGaussianBackwardMeasure C R) = ENNReal.ofReal (R * Real.log 2) := by
  have heig := exists_pos_eigenvalue_of_ne_zero_cga hC hC0
  have hγ_pos := complexGaussianWaterLevel_pos heig hR
  rw [complexGaussianBackwardMeasure_def]; split_ifs
  rw [mutualInfo_complexGaussianBackwardMeasureAtLevel hC hγ_pos]
  rcases hR.eq_or_lt with rfl | hR_pos
  · rw [complexGaussianRateAtLevel_eq_zero_of_le hγ_pos
      (le_complexGaussianWaterLevel_zero heig), zero_mul]
  · rw [complexGaussianRateAtLevel_waterLevel heig hR_pos]

/-- For every `C.PosSemidef` and `0 ≤ R`, `mutualInfo (complexGaussianBackwardMeasure C R)`
never exceeds `ENNReal.ofReal (R * Real.log 2)`. -/
theorem mutualInfo_complexGaussianBackwardMeasure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {R : ℝ} (hR : 0 ≤ R) :
    mutualInfo (complexGaussianBackwardMeasure C R) ≤ ENNReal.ofReal (R * Real.log 2) := by
  by_cases hC0 : C = 0
  · subst hC0; rw [mutualInfo_complexGaussianBackwardMeasure_zero]; exact bot_le
  · exact (mutualInfo_complexGaussianBackwardMeasure_of_ne_zero hC hC0 hR).le

/-- **Backward test-channel achievability (distortion-rate)**: for every `C.PosSemidef` and
`0 ≤ R`, there exists a joint probability measure `ρ` with first marginal
`properComplexGaussianMeasure 0 C`, integrable squared error equal to
`complexGaussianDistortionRate C R`, and mutual information at most
`ENNReal.ofReal (R * Real.log 2)` (with exact equality when `C ≠ 0`). -/
theorem exists_properComplexGaussian_backwardChannel_achievable {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {R : ℝ} (hR : 0 ≤ R) :
    ∃ ρ : Measure ((ι → ℂ) × (ι → ℂ)),
      IsProbabilityMeasure ρ ∧
      ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C ∧
      Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) ρ ∧
      ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ =
        complexGaussianDistortionRate C R ∧
      mutualInfo ρ ≤ ENNReal.ofReal (R * Real.log 2) ∧
      (C ≠ 0 → mutualInfo ρ = ENNReal.ofReal (R * Real.log 2)) :=
  ⟨complexGaussianBackwardMeasure C R,
    inferInstance,
    fst_complexGaussianBackwardMeasure hC R,
    integrable_norm_sq_sub_complexGaussianBackwardMeasure C R,
    integral_norm_sq_sub_complexGaussianBackwardMeasure hC R,
    mutualInfo_complexGaussianBackwardMeasure_le hC hR,
    fun hC0 ↦ mutualInfo_complexGaussianBackwardMeasure_of_ne_zero hC hC0 hR⟩

/-- **Backward test-channel achievability (rate-distortion)**: for every `C.PosSemidef` and
`D : ℝ` with `0 < D ∨ (C = 0 ∧ 0 ≤ D)`, there exists a joint probability measure `ρ` with first
marginal `properComplexGaussianMeasure 0 C`, integrable squared error at most `D`, and mutual
information equal to `ENNReal.ofReal (complexGaussianRateDistortion C D * Real.log 2)`. -/
theorem exists_properComplexGaussian_rateDistortion_achievable {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {D : ℝ}
    (hD : 0 < D ∨ (C = 0 ∧ 0 ≤ D)) :
    ∃ ρ : Measure ((ι → ℂ) × (ι → ℂ)),
      IsProbabilityMeasure ρ ∧
      ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C ∧
      Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) ρ ∧
      ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ ≤ D ∧
      mutualInfo ρ = ENNReal.ofReal (complexGaussianRateDistortion C D * Real.log 2) := by
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨complexGaussianBackwardMeasure 0 0, inferInstance,
      fst_complexGaussianBackwardMeasure Matrix.PosSemidef.zero 0,
      integrable_norm_sq_sub_complexGaussianBackwardMeasure 0 0, ?_, ?_⟩
    · rw [integral_norm_sq_sub_complexGaussianBackwardMeasure Matrix.PosSemidef.zero 0,
        complexGaussianDistortionRate_zero]
      exact hD.elim le_of_lt (fun h ↦ h.2)
    · rw [mutualInfo_complexGaussianBackwardMeasure_zero, complexGaussianRateDistortion_zero,
        zero_mul, ENNReal.ofReal_zero]
  · have hD_pos : 0 < D := hD.resolve_right (fun h ↦ hC0 h.1)
    rcases le_or_gt C.trace.re D with htr_le | hD_lt
    · refine ⟨complexGaussianBackwardMeasure C 0, inferInstance,
        fst_complexGaussianBackwardMeasure hC 0,
        integrable_norm_sq_sub_complexGaussianBackwardMeasure C 0, ?_, ?_⟩
      · rw [integral_norm_sq_sub_complexGaussianBackwardMeasure hC 0,
          complexGaussianDistortionRate_at_zero_rate hC]
        exact htr_le
      · rw [mutualInfo_complexGaussianBackwardMeasure_of_ne_zero hC hC0 le_rfl,
          complexGaussianRateDistortion_eq_zero_of_trace_le hC htr_le]
    · have htr_eig : C.trace.re = ∑ i : ι, max 0 (hC.isHermitian.eigenvalues i) := by
        have htr : C.trace = ∑ i : ι, (hC.isHermitian.eigenvalues i : ℂ) := by
          simpa using Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hC.isHermitian 1
        have hre : C.trace.re = ∑ i : ι, hC.isHermitian.eigenvalues i := by
          simpa [Complex.re_sum] using congrArg Complex.re htr
        rw [hre]; exact Finset.sum_congr rfl fun i _ ↦ (max_eq_right (hC.eigenvalues_nonneg i)).symm
      have hD_lt' : D < ∑ i : ι, max 0 (hC.isHermitian.eigenvalues i) := htr_eig ▸ hD_lt
      let γ := complexGaussianReverseWaterLevel hC.isHermitian.eigenvalues D
      have hγ_pos := complexGaussianReverseWaterLevel_pos hD_pos hD_lt'
      refine ⟨complexGaussianBackwardMeasureAtLevel C γ, inferInstance,
        fst_complexGaussianBackwardMeasureAtLevel hC hγ_pos.le,
        integrable_norm_sq_sub_complexGaussianBackwardMeasureAtLevel C γ, ?_, ?_⟩
      · rw [integral_norm_sq_sub_complexGaussianBackwardMeasureAtLevel hC γ,
          complexGaussianDistAtLevel_reverseWaterLevel hD_pos hD_lt']
      · rw [mutualInfo_complexGaussianBackwardMeasureAtLevel hC hγ_pos,
          complexGaussianRateDistortion_of_posSemidef hC, complexGaussianRateDistortionFromEig_def]

end Achievability

/-! ### Section 2: Concrete `Fin 2` rate-distortion witness -/

section ConcreteWitness

private lemma fin_two_diag_four_one_map_eq :
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(4 : ℂ), 1]
    have hC : C.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    Finset.univ.val.map hC.isHermitian.eigenvalues =
      Finset.univ.val.map (![4, 1] : Fin 2 → ℝ) := by
  intro C hC
  let eig := hC.isHermitian.eigenvalues
  have h1 : (C ^ 1).trace = ∑ i : Fin 2, (eig i : ℂ) := by
    simpa using Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hC.isHermitian 1
  have h2 : (C ^ 2).trace = ∑ i : Fin 2, (eig i : ℂ) ^ 2 := by
    simpa using Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hC.isHermitian 2
  have htr1 : eig 0 + eig 1 = 5 := by
    have hre := congrArg Complex.re h1
    simp only [pow_one, C, Matrix.trace_fin_two, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.add_re, Complex.re_ofNat, Complex.one_re, Fin.sum_univ_two,
      Complex.ofReal_re] at hre
    linarith
  have htr2 : eig 0 ^ 2 + eig 1 ^ 2 = 17 := by
    have hre := congrArg Complex.re h2
    have hC2 : C ^ 2 = Matrix.diagonal ![(16 : ℂ), 1] := by
      rw [sq, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    rw [hC2] at hre
    simp only [Matrix.trace_fin_two, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_re, Complex.re_ofNat,
      Complex.one_re, Fin.sum_univ_two, Complex.ofReal_re, ← Complex.ofReal_pow] at hre
    linarith
  have hfact : (eig 0 - 4) * (eig 0 - 1) = 0 := by nlinarith
  have hcases : (eig 0 = 4 ∧ eig 1 = 1) ∨ (eig 0 = 1 ∧ eig 1 = 4) := by
    rcases mul_eq_zero.mp hfact with h0 | h0
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hmult_id : (Finset.univ.val : Multiset (Fin 2)) = (0 ::ₘ 1 ::ₘ 0) := by decide
  rw [hmult_id, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
    Multiset.map_cons, Multiset.map_cons, Multiset.map_zero]
  rcases hcases with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
  · simp [eig, h0, h1']
  · simp only [eig, h0, h1', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Multiset.cons_swap 1 4 0

/-- **Concrete `Fin 2` rate-distortion achievability and converse-sharpness witness**:
for `C = Matrix.diagonal ![4, 1]` and `R = 2` bits, the unique forward reverse-waterfilling level is
`γ = 1`, `D(C, 2) = 2`, `R(C, 2) = 2`, `complexGaussianBackwardMeasure C 2` attains marginal
`properComplexGaussianMeasure 0 C`, distortion `2`, and mutual information `2 * log 2`, and no
competing coupling with `mutualInfo ≤ ENNReal.ofReal (2 * log 2)` achieves strictly smaller
distortion. -/
theorem exists_complexGaussianRateDistortion_witness_fin_two :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (hC : C.PosSemidef)
      (ρ : Measure ((Fin 2 → ℂ) × (Fin 2 → ℂ))),
      IsProbabilityMeasure ρ ∧
      C = Matrix.diagonal ![(4 : ℂ), 1] ∧
      complexGaussianWaterLevel hC.isHermitian.eigenvalues 2 = 1 ∧
      complexGaussianDistortionRate C 2 = 2 ∧
      complexGaussianRateDistortion C 2 = 2 ∧
      ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C ∧
      Integrable (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ ∑ i : Fin 2, ‖p.1 i - p.2 i‖ ^ 2) ρ ∧
      ∫ p : (Fin 2 → ℂ) × (Fin 2 → ℂ), ∑ i : Fin 2, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ = 2 ∧
      mutualInfo ρ = ENNReal.ofReal (2 * Real.log 2) ∧
      ∀ (ρ' : Measure ((Fin 2 → ℂ) × (Fin 2 → ℂ))) [IsProbabilityMeasure ρ'],
        ρ'.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C →
        Integrable (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ ∑ i : Fin 2, ‖p.1 i - p.2 i‖ ^ 2) ρ' →
        mutualInfo ρ' ≤ ENNReal.ofReal (2 * Real.log 2) →
        2 ≤ ∫ p : (Fin 2 → ℂ) × (Fin 2 → ℂ), ∑ i : Fin 2, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ' := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(4 : ℂ), 1]
  have hC : C.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hmap := fin_two_diag_four_one_map_eq
  let eig₀ : Fin 2 → ℝ := ![4, 1]
  have hrate1 : complexGaussianRateAtLevel eig₀ 1 = 2 := by
    rw [complexGaussianRateAtLevel_apply_of_pos eig₀ one_pos, Fin.sum_univ_two]
    simp [eig₀, Real.logb_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
  have hdist1 : complexGaussianDistAtLevel eig₀ 1 = 2 := by
    rw [complexGaussianDistAtLevel_apply, Fin.sum_univ_two]
    simp [eig₀]; norm_num
  have hwl : complexGaussianWaterLevel hC.isHermitian.eigenvalues 2 = 1 := by
    rw [complexGaussianWaterLevel_eq_of_map_eq hmap 2]
    exact complexGaussianWaterLevel_unique (by norm_num) one_pos hrate1
  have hD : complexGaussianDistortionRate C 2 = 2 := by
    rw [complexGaussianDistortionRate_of_posSemidef hC,
      complexGaussianDistortionRateFromEig_eq_of_map_eq hmap 2,
      complexGaussianDistortionRateFromEig_def,
      complexGaussianWaterLevel_unique (by norm_num) one_pos hrate1, hdist1]
  have hR : complexGaussianRateDistortion C 2 = 2 := by
    rw [complexGaussianRateDistortion_of_posSemidef hC,
      complexGaussianRateDistortionFromEig_eq_of_map_eq hmap 2,
      complexGaussianRateDistortionFromEig_def]
    have hsum : (2 : ℝ) < ∑ i : Fin 2, max 0 (eig₀ i) := by
      rw [Fin.sum_univ_two]; simp [eig₀]; norm_num
    rw [complexGaussianReverseWaterLevel_unique hsum one_pos hdist1, hrate1]
  have hC0 : C ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h; simp [C] at this
  refine ⟨C, hC, complexGaussianBackwardMeasure C 2, inferInstance, rfl, hwl, hD, hR,
    fst_complexGaussianBackwardMeasure hC 2,
    integrable_norm_sq_sub_complexGaussianBackwardMeasure C 2, ?_, ?_, ?_⟩
  · rw [integral_norm_sq_sub_complexGaussianBackwardMeasure hC 2, hD]
  · exact mutualInfo_complexGaussianBackwardMeasure_of_ne_zero hC hC0 (by norm_num)
  · intro ρ' _ hfst' hint' hMI'
    have hle := complexGaussianDistortionRate_le_of_mutualInfo_le hC hfst' (by norm_num) hint' hMI'
    rwa [hD] at hle

end ConcreteWitness

end InformationTheory

end
