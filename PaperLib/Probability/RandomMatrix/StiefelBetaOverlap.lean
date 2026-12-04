module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Stiefel Gaussian Subspace Overlap Beta-Product Law and Exterior Isotropy

Let `E` be a finite-dimensional real inner product space of dimension `p = Module.finrank ℝ E`
with its Borel `σ`-algebra, and let `G : Ω → Fin k → E` be `k` independent `stdGaussian E` vectors
on a probability space `(Ω, P)`. Orthonormalizing `G ω` via `InnerProductSpace.gramSchmidtNormed ℝ`
produces a random Stiefel `k`-frame whose exterior blade
`ω₀ ω = exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (G ω))` represents a
Haar-uniform random oriented `k`-plane in `⋀[ℝ]^k E`.

This module proves under standard Lean axioms:

1. **Gram–Schmidt measurability, orthogonal equivariance, and almost-sure orthonormality**:
   pointwise commutation with linear isometries (`gramSchmidtNormed_comp_linearIsometry`), Borel
   and strong measurability of frames and exterior blades, almost-sure linear independence and
   orthonormality for `k ≤ Module.finrank ℝ E`, and left orthogonal invariance in law under
   `U : E ≃ₗᵢ[ℝ] E`.
2. **Exterior blade second-moment isotropy**: for `k ≤ Module.finrank ℝ E` and every
   `ξ : ⋀[ℝ]^k E`, `∫ ω, ⟪ω₀ ω, ξ⟫_ℝ ^ 2 ∂P = ((Module.finrank ℝ E).choose k : ℝ)⁻¹ * ‖ξ‖ ^ 2`.
3. **Wilks–Bartlett / Rouault Beta-product law of squared subspace overlap**: multiplicative
   telescoping and `(k, r)`-symmetry of half-integer Beta products, and the exact law of
   `⟪ω₀ ω, exteriorPower.ιMulti ℝ k u⟫_ℝ ^ 2 = (det (⟪Q_i(ω), u_j⟫_ℝ)) ^ 2` (`1 ≤ k < p`,
   `Orthonormal ℝ u`) in both `k`-factor form `∏ j : Fin k, Beta((j + 1)/2, (p - k)/2)` and
   reduced `r = min k (p - k)` form `∏ j : Fin r, Beta((j + 1)/2, (p - r)/2)`.
4. **Full-dimension Dirac boundary and three-dimensional witness**: atomic law `Measure.dirac 1`
   at `k = Module.finrank ℝ E`, and a concrete witness on `EuclideanSpace ℝ (Fin 3)` at `k = 2`.

## Main declarations

- `ProbabilityTheory.gramSchmidtNormed_comp_linearIsometry`,
  `ProbabilityTheory.measurable_gramSchmidtNormed_frame`,
  `ProbabilityTheory.stronglyMeasurable_ιMulti_gramSchmidtNormed`
- `ProbabilityTheory.ae_orthonormal_gramSchmidtNormed_pi_stdGaussian`,
  `ProbabilityTheory.HasLaw.hasLaw_linearIsometryEquiv_gramSchmidtNormed`
- `ProbabilityTheory.HasLaw.integral_sq_inner_ιMulti_gramSchmidtNormed`,
  `ProbabilityTheory.map_mul_betaMeasure_prod_betaMeasure_add`,
  `ProbabilityTheory.map_prod_pi_betaMeasure_comm`
- `ProbabilityTheory.HasLaw.hasLaw_sq_inner_ιMulti_gramSchmidtNormed`,
  `ProbabilityTheory.HasLaw.hasLaw_sq_inner_ιMulti_gramSchmidtNormed_min`,
  `ProbabilityTheory.HasLaw.hasLaw_sq_det_inner_gramSchmidtNormed_min`
- `ProbabilityTheory.HasLaw.hasLaw_sq_inner_ιMulti_gramSchmidtNormed_of_finrank_eq`,
  `ProbabilityTheory.exists_stiefelBetaOverlap_euclideanThree_witness`
-/

public section
noncomputable section
open Finset InnerProductSpace MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory
section GramSchmidtEquivariance

private theorem gramSchmidtNormed_eq_inv_norm_smul {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] (f : ι → E) (n : ι) :
    gramSchmidtNormed ℝ f n = ‖gramSchmidt ℝ f n‖⁻¹ • gramSchmidt ℝ f n := by
  have hmem : gramSchmidtNormed ℝ f n ∈ Submodule.span ℝ ({gramSchmidt ℝ f n} : Set E) := by
    have hspan := span_gramSchmidtNormed (𝕜 := ℝ) f {n}
    rw [Set.image_singleton, Set.image_singleton] at hspan
    exact hspan ▸ Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  by_cases h0 : gramSchmidt ℝ f n = 0
  · simp [← hc, h0]
  · have hnorm : ‖gramSchmidt ℝ f n‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have h1 : c * ‖gramSchmidt ℝ f n‖ ^ 2 = ‖gramSchmidt ℝ f n‖ := by
      simpa [← hc, real_inner_smul_left, inner_gramSchmidt_eq_norm_sq] using
        inner_gramSchmidtNormed_eq_norm (𝕜 := ℝ) f n
    have hc_eq : c = ‖gramSchmidt ℝ f n‖⁻¹ :=
      mul_right_cancel₀ (pow_ne_zero 2 hnorm)
        (by rw [h1, sq, ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul])
    rw [← hc, hc_eq]

private theorem norm_gramSchmidtNormed_le_one {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] (f : ι → E) (n : ι) :
    ‖gramSchmidtNormed ℝ f n‖ ≤ 1 := by
  by_cases h0 : gramSchmidtNormed ℝ f n = 0
  · simp [h0]
  · exact (gramSchmidtNormed_unit_length' h0).le

private theorem gramSchmidt_comp_linearIsometry {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    (U : E →ₗᵢ[ℝ] F) (f : ι → E) (n : ι) :
    gramSchmidt ℝ (U ∘ f) n = U (gramSchmidt ℝ f n) := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    rw [gramSchmidt_def, gramSchmidt_def, map_sub, Function.comp_apply, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ih i (Finset.mem_Iio.mp hi), Submodule.starProjection_singleton,
      Submodule.starProjection_singleton, map_smul]
    simp [U.inner_map_map, U.norm_map]

/-- Gram–Schmidt orthonormalization commutes pointwise with every real linear isometry. -/
theorem gramSchmidtNormed_comp_linearIsometry {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    (U : E →ₗᵢ[ℝ] F) (f : ι → E) :
    gramSchmidtNormed ℝ (U ∘ f) = U ∘ gramSchmidtNormed ℝ f := by
  ext n
  rw [Function.comp_apply, gramSchmidtNormed_eq_inv_norm_smul, gramSchmidtNormed_eq_inv_norm_smul,
    gramSchmidt_comp_linearIsometry U f n, U.norm_map, map_smul]

private theorem continuous_exteriorPower_ιMulti {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    Continuous (exteriorPower.ιMulti ℝ k : (Fin k → E) → ⋀[ℝ]^k E) :=
  ((exteriorPower.ιMulti ℝ k : E [⋀^Fin k]→ₗ[ℝ] ⋀[ℝ]^k E).toMultilinearMap.mkContinuous 1
    fun m ↦ by simpa using exteriorPower.norm_ιMulti_le_prod_norm m).cont

private theorem norm_ιMulti_gramSchmidtNormed_le_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (g : Fin k → E) :
    ‖exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g)‖ ≤ 1 :=
  (exteriorPower.norm_ιMulti_le_prod_norm _).trans
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_gramSchmidtNormed_le_one g i)

private theorem norm_ιMulti_sq_of_orthonormal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) :
    ‖exteriorPower.ιMulti ℝ k v‖ ^ 2 = 1 := by
  rw [exteriorPower.norm_ιMulti_sq]
  have hgram : Matrix.gram ℝ v = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.gram_apply, hv.1 i]
    · simp [Matrix.gram_apply, hv.2 hij, hij]
  simp [hgram]

private theorem exteriorPower_basis_apply_eq_ιMulti {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p k : ℕ} (b : OrthonormalBasis (Fin p) ℝ E) (I : Set.powersetCard (Fin p) k) :
    b.exteriorPower k I =
      exteriorPower.ιMulti ℝ k (b ∘ Set.powersetCard.ofFinEmbEquiv.symm I) := by
  rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
    exteriorPower.coe_basis, OrthonormalBasis.coe_toBasis]
  exact Subtype.ext (by simp)

private theorem exists_linearIsometryEquiv_comp_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {u₁ u₂ : Fin k → E} (hu₁ : Orthonormal ℝ u₁) (hu₂ : Orthonormal ℝ u₂) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ j : Fin k, U (u₁ j) = u₂ j := by
  classical
  have hk : k ≤ Module.finrank ℝ E := by
    simpa using hu₁.linearIndependent.fintype_card_le_finrank
  let p := Module.finrank ℝ E
  let s : Set (Fin p) := Set.range (Fin.castLE hk)
  let extFrame (u : Fin k → E) : Fin p → E := fun i ↦ if hi : (i : ℕ) < k then u ⟨i, hi⟩ else 0
  have hdom (u : Fin k → E) (hu : Orthonormal ℝ u) :
      Orthonormal ℝ (s.domRestrict (extFrame u)) := by
    have heq : s.domRestrict (extFrame u) =
        fun x : s ↦ u ⟨(x : Fin p), by rcases x.2 with ⟨j, hj⟩; simp [← hj]⟩ := by
      ext ⟨i, ⟨j, hj⟩⟩
      have hi : (i : ℕ) < k := by simp [← hj]
      simp [Set.domRestrict, extFrame, hi]
    rw [heq]
    exact hu.comp _ fun _ _ h ↦ Subtype.ext (Fin.ext (congr_arg (fun z : Fin k ↦ z.1) h))
  have hcard : Module.finrank ℝ E = Fintype.card (Fin p) := by simp [p]
  obtain ⟨b₁, hb₁⟩ := (hdom u₁ hu₁).exists_orthonormalBasis_extension_of_card_eq hcard
  obtain ⟨b₂, hb₂⟩ := (hdom u₂ hu₂).exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b₁.repr.trans b₂.repr.symm, fun j ↦ ?_⟩
  have hj_mem : Fin.castLE hk j ∈ s := ⟨j, rfl⟩
  have h1 : b₁ (Fin.castLE hk j) = u₁ j := by rw [hb₁ _ hj_mem]; simp [extFrame, j.isLt]
  have h2 : b₂ (Fin.castLE hk j) = u₂ j := by rw [hb₂ _ hj_mem]; simp [extFrame, j.isLt]
  rw [← h1, ← h2]; simp

end GramSchmidtEquivariance

section MeasurabilityAndOrthonormality

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Borel measurability of `ω ↦ InnerProductSpace.gramSchmidtNormed ℝ (G ω)`. -/
theorem measurable_gramSchmidtNormed_frame {k : ℕ} {G : Ω → Fin k → E} (hG : Measurable G) :
    Measurable fun ω ↦ InnerProductSpace.gramSchmidtNormed ℝ (G ω) :=
  measurable_pi_iff.mpr fun i ↦ Measurable.gramSchmidtNormed (measurable_pi_iff.mp hG) i

/-- `P`-almost-everywhere measurability of `ω ↦ InnerProductSpace.gramSchmidtNormed ℝ (G ω)`. -/
theorem aemeasurable_gramSchmidtNormed_frame {k : ℕ} {G : Ω → Fin k → E} (hG : AEMeasurable G P) :
    AEMeasurable (fun ω ↦ InnerProductSpace.gramSchmidtNormed ℝ (G ω)) P :=
  (measurable_gramSchmidtNormed_frame measurable_id).comp_aemeasurable hG

/-- Strong measurability of the Gram–Schmidt exterior `k`-blade in `⋀[ℝ]^k E`. -/
theorem stronglyMeasurable_ιMulti_gramSchmidtNormed {k : ℕ} {G : Ω → Fin k → E}
    (hG : Measurable G) :
    StronglyMeasurable
      (fun ω ↦ exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (G ω))) :=
  (continuous_exteriorPower_ιMulti (E := E) k).comp_stronglyMeasurable
    (measurable_gramSchmidtNormed_frame hG).stronglyMeasurable

/-- `P`-almost-everywhere strong measurability of the Gram–Schmidt exterior `k`-blade. -/
theorem aestronglyMeasurable_ιMulti_gramSchmidtNormed {k : ℕ} {G : Ω → Fin k → E}
    (hG : AEMeasurable G P) :
    AEStronglyMeasurable
      (fun ω ↦ exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (G ω))) P :=
  (continuous_exteriorPower_ιMulti (E := E) k).comp_aestronglyMeasurable
    (aemeasurable_gramSchmidtNormed_frame hG).aestronglyMeasurable

/-- Borel measurability of the Gram–Schmidt exterior `k`-blade when `⋀[ℝ]^k E` is Borel. -/
theorem measurable_ιMulti_gramSchmidtNormed {k : ℕ}
    [MeasurableSpace (⋀[ℝ]^k E)] [BorelSpace (⋀[ℝ]^k E)] {G : Ω → Fin k → E} (hG : Measurable G) :
    Measurable (fun ω ↦ exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (G ω))) :=
  (stronglyMeasurable_ιMulti_gramSchmidtNormed hG).measurable

/-- `P`-almost-everywhere measurability of the Gram–Schmidt exterior `k`-blade. -/
theorem aemeasurable_ιMulti_gramSchmidtNormed {k : ℕ}
    [MeasurableSpace (⋀[ℝ]^k E)] [BorelSpace (⋀[ℝ]^k E)]
    {G : Ω → Fin k → E} (hG : AEMeasurable G P) :
    AEMeasurable
      (fun ω ↦ exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (G ω))) P :=
  (aestronglyMeasurable_ιMulti_gramSchmidtNormed hG).aemeasurable

private theorem measurableSet_linearIndependent (k : ℕ) :
    MeasurableSet {g : Fin k → E | LinearIndependent ℝ g} := by
  have h_eq : {g : Fin k → E | LinearIndependent ℝ g} =
      (exteriorPower.ιMulti ℝ k : (Fin k → E) → ⋀[ℝ]^k E) ⁻¹' ({0}ᶜ) := by
    ext g; simp [exteriorPower.ιMulti_ne_zero_iff]
  exact h_eq ▸ (isClosed_singleton.isOpen_compl.preimage
    (continuous_exteriorPower_ιMulti (E := E) k)).measurableSet

private theorem ae_notMem_submodule_stdGaussian {W : Submodule ℝ E}
    (hW : Module.finrank ℝ W < Module.finrank ℝ E) :
    ∀ᵐ x ∂stdGaussian E, x ∉ W := by
  have hadd := Submodule.finrank_add_finrank_orthogonal W
  have hpos : (0 : ℝ) < (Module.finrank ℝ Wᗮ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hae_chi := Submodule.map_norm_sq_starProjection_stdGaussian Wᗮ ▸
    TauCeti.Probability.ae_pos_chiSquaredMeasure hpos
  filter_upwards [ae_of_ae_map (by fun_prop) hae_chi] with x hx hmem
  have hzero : Wᗮ.starProjection x = 0 := by
    rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
      Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  simp [hzero] at hx

/-- Under `Measure.pi (fun _ : Fin k ↦ stdGaussian E)` with `k ≤ Module.finrank ℝ E`, a random
`k`-tuple in `E` is almost surely linearly independent. -/
theorem ae_linearIndependent_pi_stdGaussian {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ g ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E), LinearIndependent ℝ g := by
  induction k with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ linearIndependent_empty_type
  | succ m ih =>
    classical
    let μ_tail : Measure (Fin m → E) := Measure.pi fun _ : Fin m ↦ stdGaussian E
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ stdGaussian E) 0).symm
    have hmeas_swap : MeasurableSet
        {q : (Fin m → E) × E | LinearIndependent ℝ (Fin.cons q.2 q.1)} :=
      ((Measurable.comp_finCons measurable_id).comp measurable_swap)
        (measurableSet_linearIndependent (m + 1))
    have hae_swap : ∀ᵐ q ∂(μ_tail.prod (stdGaussian E)),
        LinearIndependent ℝ (Fin.cons q.2 q.1) := by
      rw [Measure.ae_prod_iff_ae_ae hmeas_swap]
      filter_upwards [ih (Nat.le_of_succ_le hk)] with g_tail hli_tail
      have hW_lt : Module.finrank ℝ (Submodule.span ℝ (Set.range g_tail)) <
          Module.finrank ℝ E := by
        rw [finrank_span_eq_card hli_tail, Fintype.card_fin]; omega
      filter_upwards [ae_notMem_submodule_stdGaussian hW_lt] with g₀ hg₀
      exact linearIndependent_finCons.mpr ⟨hli_tail, hg₀⟩
    have hae_prod :
        ∀ᵐ p ∂((stdGaussian E).prod μ_tail), LinearIndependent ℝ (Fin.cons p.1 p.2) := by
      rw [← Measure.prod_swap (μ := μ_tail) (ν := stdGaussian E)]
      exact (ae_map_iff MeasurableEquiv.prodComm.measurable.aemeasurable
        (Measurable.comp_finCons measurable_id (measurableSet_linearIndependent (m + 1)))).mpr
        hae_swap
    have hpull : ∀ᵐ p ∂((stdGaussian E).prod μ_tail), LinearIndependent ℝ
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0).symm p) := by
      filter_upwards [hae_prod] with p hp
      rwa [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    rw [← hmp.map_eq]
    exact (ae_map_iff
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0).symm.measurable.aemeasurable
      (measurableSet_linearIndependent (m + 1))).mpr hpull

/-- If `G : Ω → Fin k → E` has law `Measure.pi (fun _ ↦ stdGaussian E)` and
`k ≤ Module.finrank ℝ E`, then `G ω` is `P`-almost surely linearly independent. -/
theorem HasLaw.ae_linearIndependent_pi_stdGaussian {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P) (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (G ω) :=
  ae_of_ae_map hG.aemeasurable
    (hG.map_eq.symm ▸ ProbabilityTheory.ae_linearIndependent_pi_stdGaussian hk)

/-- Mutually independent `stdGaussian E` vectors `G : Fin k → Ω → E` with `k ≤ Module.finrank ℝ E`
are `P`-almost surely linearly independent. -/
theorem iIndepFun.ae_linearIndependent_stdGaussian
    {k : ℕ} {G : Fin k → Ω → E} (hindep : iIndepFun G P)
    (hlaw : ∀ i, HasLaw (G i) (stdGaussian E) P) (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun i ↦ G i ω) :=
  (hindep.hasLaw_pi hlaw).ae_linearIndependent_pi_stdGaussian hk

/-- Under `Measure.pi (fun _ : Fin k ↦ stdGaussian E)` with `k ≤ Module.finrank ℝ E`,
`InnerProductSpace.gramSchmidtNormed ℝ g` is almost surely orthonormal. -/
theorem ae_orthonormal_gramSchmidtNormed_pi_stdGaussian {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ g ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E),
      Orthonormal ℝ (InnerProductSpace.gramSchmidtNormed ℝ g) :=
  (ae_linearIndependent_pi_stdGaussian hk).mono fun _ ↦ gramSchmidtNormed_orthonormal

/-- If `G : Ω → Fin k → E` has law `Measure.pi (fun _ ↦ stdGaussian E)` and
`k ≤ Module.finrank ℝ E`, then `InnerProductSpace.gramSchmidtNormed ℝ (G ω)` is `P`-almost surely
orthonormal. -/
theorem HasLaw.ae_orthonormal_gramSchmidtNormed_pi_stdGaussian {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P) (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ ω ∂P, Orthonormal ℝ (InnerProductSpace.gramSchmidtNormed ℝ (G ω)) :=
  (hG.ae_linearIndependent_pi_stdGaussian hk).mono fun _ ↦ gramSchmidtNormed_orthonormal

/-- For mutually independent `stdGaussian E` vectors `G : Fin k → Ω → E` with
`k ≤ Module.finrank ℝ E`, `InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ G i ω)` is `P`-almost
surely orthonormal. -/
theorem iIndepFun.ae_orthonormal_gramSchmidtNormed_stdGaussian
    {k : ℕ} {G : Fin k → Ω → E} (hindep : iIndepFun G P)
    (hlaw : ∀ i, HasLaw (G i) (stdGaussian E) P) (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ ω ∂P, Orthonormal ℝ (InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ G i ω)) :=
  (hindep.hasLaw_pi hlaw).ae_orthonormal_gramSchmidtNormed_pi_stdGaussian hk

private theorem map_linearIsometryEquiv_pi_stdGaussian {k : ℕ} (U : E ≃ₗᵢ[ℝ] E) :
    (Measure.pi fun _ : Fin k ↦ stdGaussian E).map (fun g i ↦ U (g i)) =
      Measure.pi fun _ : Fin k ↦ stdGaussian E := by
  rw [Measure.pi_map_pi fun _ ↦ U.continuous.measurable.aemeasurable]; simp [stdGaussian_map U]

/-- Left action of any `U : E ≃ₗᵢ[ℝ] E` preserves the law of `gramSchmidtNormed ℝ` under
`Measure.pi (fun _ : Fin k ↦ stdGaussian E)`. -/
theorem map_linearIsometryEquiv_gramSchmidtNormed_pi_stdGaussian {k : ℕ} (U : E ≃ₗᵢ[ℝ] E) :
    ((Measure.pi fun _ : Fin k ↦ stdGaussian E).map
      fun g i ↦ U (InnerProductSpace.gramSchmidtNormed ℝ g i)) =
      (Measure.pi fun _ : Fin k ↦ stdGaussian E).map (InnerProductSpace.gramSchmidtNormed ℝ) := by
  have hU_meas : Measurable fun g : Fin k → E ↦ fun i ↦ U (g i) :=
    measurable_pi_iff.mpr fun i ↦ U.continuous.measurable.comp (measurable_pi_apply i)
  have hgs_meas : Measurable (InnerProductSpace.gramSchmidtNormed ℝ : (Fin k → E) → Fin k → E) :=
    measurable_gramSchmidtNormed_frame measurable_id
  have hcomm : (fun g : Fin k → E ↦ fun i ↦ U (InnerProductSpace.gramSchmidtNormed ℝ g i)) =
      (InnerProductSpace.gramSchmidtNormed ℝ) ∘ (fun g i ↦ U (g i)) := by
    ext g i; exact (congr_fun (gramSchmidtNormed_comp_linearIsometry U.toLinearIsometry g) i).symm
  rw [hcomm, ← Measure.map_map hgs_meas hU_meas, map_linearIsometryEquiv_pi_stdGaussian U]

/-- Orthogonal equivariance in law: for `G` with law `Measure.pi (fun _ ↦ stdGaussian E)` and
`U : E ≃ₗᵢ[ℝ] E`, `fun ω i ↦ U (gramSchmidtNormed ℝ (G ω) i)` has the canonical Stiefel law. -/
theorem HasLaw.hasLaw_linearIsometryEquiv_gramSchmidtNormed {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P) (U : E ≃ₗᵢ[ℝ] E) :
    HasLaw (fun ω i ↦ U (InnerProductSpace.gramSchmidtNormed ℝ (G ω) i))
      ((Measure.pi fun _ : Fin k ↦ stdGaussian E).map (InnerProductSpace.gramSchmidtNormed ℝ))
      P := by
  have hmeas : Measurable fun g : Fin k → E ↦
      fun i ↦ U (InnerProductSpace.gramSchmidtNormed ℝ g i) :=
    measurable_pi_iff.mpr fun i ↦ U.continuous.measurable.comp
      ((measurable_pi_apply i).comp (measurable_gramSchmidtNormed_frame measurable_id))
  exact (HasLaw.mk hmeas.aemeasurable
    (map_linearIsometryEquiv_gramSchmidtNormed_pi_stdGaussian U)).fun_comp hG

/-- Orthogonal equivariance of pushforward measures under `U : E ≃ₗᵢ[ℝ] E`. -/
theorem HasLaw.map_linearIsometryEquiv_gramSchmidtNormed_eq {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P) (U : E ≃ₗᵢ[ℝ] E) :
    P.map (fun ω i ↦ U (InnerProductSpace.gramSchmidtNormed ℝ (G ω) i)) =
      P.map (fun ω ↦ InnerProductSpace.gramSchmidtNormed ℝ (G ω)) :=
  (hG.hasLaw_linearIsometryEquiv_gramSchmidtNormed U).map_eq.trans
    ((hasLaw_map (measurable_gramSchmidtNormed_frame measurable_id).aemeasurable).fun_comp
      hG).map_eq.symm

/-- Orthogonal equivariance of pushforward measures for an independent `stdGaussian E` family. -/
theorem iIndepFun.map_linearIsometryEquiv_gramSchmidtNormed_eq
    {k : ℕ} {G : Fin k → Ω → E} (hindep : iIndepFun G P)
    (hlaw : ∀ i, HasLaw (G i) (stdGaussian E) P) (U : E ≃ₗᵢ[ℝ] E) :
    P.map (fun ω i ↦ U (InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ G j ω) i)) =
      P.map (fun ω ↦ InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ G j ω)) :=
  (hindep.hasLaw_pi hlaw).map_linearIsometryEquiv_gramSchmidtNormed_eq U

end MeasurabilityAndOrthonormality

section ExteriorIsotropy

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_inner_mul_inner_pi_stdGaussian {k : ℕ} (ξ₁ ξ₂ : ⋀[ℝ]^k E) :
    Integrable
      (fun g : Fin k → E ↦
        ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g), ξ₁⟫_ℝ *
        ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g), ξ₂⟫_ℝ)
      (Measure.pi fun _ : Fin k ↦ stdGaussian E) := by
  have hblade := stronglyMeasurable_ιMulti_gramSchmidtNormed (E := E) (k := k) measurable_id
  have hm (ξ : ⋀[ℝ]^k E) : AEStronglyMeasurable
      (fun g : Fin k → E ↦
        ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g), ξ⟫_ℝ)
      (Measure.pi fun _ : Fin k ↦ stdGaussian E) :=
    ((continuous_id.inner continuous_const).comp_stronglyMeasurable hblade).aestronglyMeasurable
  have hbnd (g : Fin k → E) (ξ : ⋀[ℝ]^k E) :
      |⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g), ξ⟫_ℝ| ≤ ‖ξ‖ :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_ιMulti_gramSchmidtNormed_le_one g)
        (norm_nonneg _)).trans_eq (one_mul _))
  refine Integrable.of_bound ((hm ξ₁).mul (hm ξ₂)) (‖ξ₁‖ * ‖ξ₂‖)
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hbnd g ξ₁) (hbnd g ξ₂) (abs_nonneg _) (norm_nonneg _)

private theorem integral_inner_mul_inner_map_eq_pi_stdGaussian {k : ℕ}
    (U : E ≃ₗᵢ[ℝ] E) (ξ₁ ξ₂ : ⋀[ℝ]^k E) :
    ∫ g, ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
            exteriorPower.map k U.toLinearMap ξ₁⟫_ℝ *
          ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
            exteriorPower.map k U.toLinearMap ξ₂⟫_ℝ
      ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E) =
    ∫ g, ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g), ξ₁⟫_ℝ *
          ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g), ξ₂⟫_ℝ
      ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E) := by
  let μ := Measure.pi fun _ : Fin k ↦ stdGaussian E
  let φ : (Fin k → E) → Fin k → E := fun g i ↦ U (g i)
  let f : (Fin k → E) → ℝ := fun g ↦
    ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
        exteriorPower.map k U.toLinearMap ξ₁⟫_ℝ *
    ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
        exteriorPower.map k U.toLinearMap ξ₂⟫_ℝ
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦ U.continuous.measurable.comp (measurable_pi_apply i)
  have hφ_map : μ.map φ = μ := map_linearIsometryEquiv_pi_stdGaussian U
  have hf_meas : AEStronglyMeasurable f (μ.map φ) :=
    hφ_map.symm ▸ (integrable_inner_mul_inner_pi_stdGaussian _ _).aestronglyMeasurable
  have hint : ∫ g, f g ∂μ = ∫ g, f (φ g) ∂μ := by
    conv_lhs => rw [← hφ_map]
    exact integral_map hφ_meas.aemeasurable hf_meas
  rw [hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  have hgs := gramSchmidtNormed_comp_linearIsometry U.toLinearIsometry g
  have hmap (ξ : ⋀[ℝ]^k E) :
      ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (φ g)),
        exteriorPower.map k U.toLinearMap ξ⟫_ℝ =
      ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g), ξ⟫_ℝ := by
    rw [show InnerProductSpace.gramSchmidtNormed ℝ (φ g) =
        U.toLinearIsometry.toLinearMap ∘ InnerProductSpace.gramSchmidtNormed ℝ g from hgs,
      ← exteriorPower.map_apply_ιMulti]
    exact exteriorPower.inner_map_map U.toLinearIsometry _ ξ
  exact congrArg₂ (· * ·) (hmap ξ₁) (hmap ξ₂)

private theorem integral_sq_inner_orthonormal_eq_pi_stdGaussian {k : ℕ}
    {u₁ u₂ : Fin k → E} (hu₁ : Orthonormal ℝ u₁) (hu₂ : Orthonormal ℝ u₂) :
    ∫ g, ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
            exteriorPower.ιMulti ℝ k u₁⟫_ℝ ^ 2 ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E) =
    ∫ g, ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
            exteriorPower.ιMulti ℝ k u₂⟫_ℝ ^ 2 ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_comp_eq hu₁ hu₂
  have hblade : exteriorPower.map k U.toLinearMap (exteriorPower.ιMulti ℝ k u₁) =
      exteriorPower.ιMulti ℝ k u₂ := by
    rw [exteriorPower.map_apply_ιMulti]; congr 1; ext j; exact hU j
  simpa only [sq, hblade] using
    (integral_inner_mul_inner_map_eq_pi_stdGaussian U
      (exteriorPower.ιMulti ℝ k u₁) (exteriorPower.ιMulti ℝ k u₁)).symm

private theorem integral_inner_basis_mul_eq_zero_of_ne {k : ℕ}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {I J : Set.powersetCard (Fin (Module.finrank ℝ E)) k} (hIJ : I ≠ J) :
    ∫ g, ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
            b.exteriorPower k I⟫_ℝ *
          ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
            b.exteriorPower k J⟫_ℝ
      ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E) = 0 := by
  classical
  have hnot_sub : ¬ (I.1 ⊆ J.1) := fun hsub ↦
    hIJ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2])))
  obtain ⟨i₀, hi₀I, hi₀J⟩ := Finset.not_subset.mp hnot_sub
  let flip : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
      if i = i₀ then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let U : E ≃ₗᵢ[ℝ] E := b.repr.trans (flip.trans b.repr.symm)
  have hU_apply (i : Fin (Module.finrank ℝ E)) : U (b i) = if i = i₀ then -b i else b i := by
    apply b.repr.injective; ext j
    simp only [U, flip, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      OrthonormalBasis.repr_apply_apply, LinearIsometryEquiv.piLpCongrRight_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi hj; simp
    · subst hi; simp [hj, b.orthonormal.2 hj]
    · subst hj; simp [hi, b.orthonormal.2 (Ne.symm hi)]
    · simp [hi, hj]
  have hmap_J : exteriorPower.map k U.toLinearMap (b.exteriorPower k J) = b.exteriorPower k J := by
    rw [exteriorPower_basis_apply_eq_ιMulti, exteriorPower.map_apply_ιMulti]
    congr 1; ext r
    have hmem := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨r, rfl⟩
    have hne : Set.powersetCard.ofFinEmbEquiv.symm J r ≠ i₀ := fun h ↦ hi₀J (h ▸ hmem)
    simp [Function.comp_apply, hU_apply, hne]
  have hmap_I : exteriorPower.map k U.toLinearMap (b.exteriorPower k I) =
      -b.exteriorPower k I := by
    obtain ⟨r₀, hr₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I i₀).mpr hi₀I
    rw [exteriorPower_basis_apply_eq_ιMulti, exteriorPower.map_apply_ιMulti]
    let vI : Fin k → E := b ∘ Set.powersetCard.ofFinEmbEquiv.symm I
    have hupd : (U.toLinearMap : E → E) ∘ vI = Function.update vI r₀ ((-1 : ℝ) • vI r₀) := by
      ext r
      by_cases hrr : r = r₀
      · subst hrr; simpa [vI, Function.comp_apply, hr₀] using hU_apply i₀
      · have hne : Set.powersetCard.ofFinEmbEquiv.symm I r ≠ i₀ := fun h ↦
          hrr ((Set.powersetCard.ofFinEmbEquiv.symm I).injective (h.trans hr₀.symm))
        simpa [vI, Function.comp_apply, Function.update_of_ne hrr, hne] using
          hU_apply (Set.powersetCard.ofFinEmbEquiv.symm I r)
    change exteriorPower.ιMulti ℝ k ((U.toLinearMap : E → E) ∘ vI) = -exteriorPower.ιMulti ℝ k vI
    rw [hupd, AlternatingMap.map_update_smul, Function.update_eq_self, neg_one_smul]
  have heq := integral_inner_mul_inner_map_eq_pi_stdGaussian U
    (b.exteriorPower k I) (b.exteriorPower k J)
  rw [hmap_I, hmap_J] at heq
  simp only [inner_neg_right, neg_mul, integral_neg] at heq
  linarith

private theorem integral_sq_inner_of_isotropic_orthonormalBasis
    {α F ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] [Nonempty ι]
    (B : OrthonormalBasis ι ℝ F) (ω₀ : α → F)
    (hint : ∀ x y : F, Integrable (fun a ↦ ⟪ω₀ a, x⟫_ℝ * ⟪ω₀ a, y⟫_ℝ) μ)
    (hnorm : ∀ᵐ a ∂μ, ‖ω₀ a‖ ^ 2 = 1)
    (hdiag_eq : ∀ i j : ι, ∫ a, ⟪ω₀ a, B i⟫_ℝ ^ 2 ∂μ = ∫ a, ⟪ω₀ a, B j⟫_ℝ ^ 2 ∂μ)
    (hoff : ∀ {i j : ι}, i ≠ j → ∫ a, ⟪ω₀ a, B i⟫_ℝ * ⟪ω₀ a, B j⟫_ℝ ∂μ = 0) (ξ : F) :
    ∫ a, ⟪ω₀ a, ξ⟫_ℝ ^ 2 ∂μ = (Fintype.card ι : ℝ)⁻¹ * ‖ξ‖ ^ 2 := by
  let i₀ : ι := Classical.arbitrary ι
  let c : ℝ := ∫ a, ⟪ω₀ a, B i₀⟫_ℝ ^ 2 ∂μ
  have hdiag (i : ι) : ∫ a, ⟪ω₀ a, B i⟫_ℝ ^ 2 ∂μ = c := hdiag_eq i i₀
  have hsum_diag : ∑ i : ι, ∫ a, ⟪ω₀ a, B i⟫_ℝ ^ 2 ∂μ = 1 := by
    rw [← integral_finsetSum _ fun i _ ↦ by simpa only [sq] using hint (B i) (B i)]
    have hparseval (a : α) : (∑ i : ι, ⟪ω₀ a, B i⟫_ℝ ^ 2) = ‖ω₀ a‖ ^ 2 := by
      simpa [real_inner_comm] using B.sum_sq_inner_right (ω₀ a)
    simp_rw [hparseval]
    exact (integral_congr_ae hnorm).trans (by simp)
  have hc_eq : c = (Fintype.card ι : ℝ)⁻¹ := by
    have hsum_c : (∑ _i : ι, c) = 1 := by simpa only [hdiag] using hsum_diag
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_c
    exact eq_inv_of_mul_eq_one_right hsum_c
  have hexp (a : α) : ⟪ω₀ a, ξ⟫_ℝ ^ 2 =
      ∑ i : ι, ∑ j : ι, (⟪B i, ξ⟫_ℝ * ⟪B j, ξ⟫_ℝ) * (⟪ω₀ a, B i⟫_ℝ * ⟪ω₀ a, B j⟫_ℝ) := by
    conv_lhs => rw [← B.sum_repr' ξ]
    rw [inner_sum]; simp_rw [inner_smul_right]; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hint (B i) (B j)).const_mul _]
  have hinner_sum (i : ι) :
      ∫ a, (∑ j : ι, (⟪B i, ξ⟫_ℝ * ⟪B j, ξ⟫_ℝ) * (⟪ω₀ a, B i⟫_ℝ * ⟪ω₀ a, B j⟫_ℝ)) ∂μ =
        ⟪B i, ξ⟫_ℝ ^ 2 * c := by
    rw [integral_finsetSum _ fun j _ ↦ (hint (B i) (B j)).const_mul _, Finset.sum_eq_single i]
    · rw [integral_const_mul]; simp_rw [← sq]; rw [hdiag i]
    · intro j _ hji; rw [integral_const_mul, hoff hji.symm, mul_zero]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ i))
  calc
    (∑ i : ι, ∫ a, (∑ j : ι, (⟪B i, ξ⟫_ℝ * ⟪B j, ξ⟫_ℝ) * (⟪ω₀ a, B i⟫_ℝ * ⟪ω₀ a, B j⟫_ℝ)) ∂μ)
      = (∑ i : ι, ⟪B i, ξ⟫_ℝ ^ 2) * c :=
        (Finset.sum_congr rfl fun i _ ↦ hinner_sum i).trans (Finset.sum_mul _ _ _).symm
    _ = (Fintype.card ι : ℝ)⁻¹ * ‖ξ‖ ^ 2 := by rw [B.sum_sq_inner_right ξ, hc_eq, mul_comm]

/-- Exterior blade second-moment isotropy on the canonical Gaussian product space: for
`k ≤ Module.finrank ℝ E` and every `ξ : ⋀[ℝ]^k E`, the expected squared inner product with the
Gram–Schmidt exterior `k`-blade equals `((Module.finrank ℝ E).choose k : ℝ)⁻¹ * ‖ξ‖ ^ 2`. -/
theorem integral_sq_inner_ιMulti_gramSchmidtNormed_pi_stdGaussian {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) (ξ : ⋀[ℝ]^k E) :
    ∫ g, ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g), ξ⟫_ℝ ^ 2
      ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E) =
      ((Module.finrank ℝ E).choose k : ℝ)⁻¹ * ‖ξ‖ ^ 2 := by
  classical
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hcard : Fintype.card (Set.powersetCard (Fin (Module.finrank ℝ E)) k) =
      (Module.finrank ℝ E).choose k :=
    (Module.finrank_eq_card_basis (b.exteriorPower k).toBasis).symm.trans
      (exteriorPower.finrank_eq ℝ E k)
  have : Nonempty (Set.powersetCard (Fin (Module.finrank ℝ E)) k) :=
    Fintype.card_pos_iff.mp (hcard ▸ Nat.choose_pos hk)
  have hae_norm_one : ∀ᵐ g ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E),
      ‖exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g)‖ ^ 2 = 1 :=
    (ae_orthonormal_gramSchmidtNormed_pi_stdGaussian hk).mono fun _ ↦ norm_ιMulti_sq_of_orthonormal
  have hdiag_eq (I J : Set.powersetCard (Fin (Module.finrank ℝ E)) k) :
      ∫ g, ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
              b.exteriorPower k I⟫_ℝ ^ 2 ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E) =
      ∫ g, ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
              b.exteriorPower k J⟫_ℝ ^ 2 ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E) := by
    rw [exteriorPower_basis_apply_eq_ιMulti b I, exteriorPower_basis_apply_eq_ιMulti b J]
    exact integral_sq_inner_orthonormal_eq_pi_stdGaussian
      (b.orthonormal.comp _ (Set.powersetCard.ofFinEmbEquiv.symm I).injective)
      (b.orthonormal.comp _ (Set.powersetCard.ofFinEmbEquiv.symm J).injective)
  rw [← hcard]
  exact integral_sq_inner_of_isotropic_orthonormalBasis (b.exteriorPower k)
    (fun g ↦ exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g))
    integrable_inner_mul_inner_pi_stdGaussian hae_norm_one hdiag_eq
    (fun hIJ ↦ integral_inner_basis_mul_eq_zero_of_ne b hIJ) ξ

/-- Exterior blade second-moment isotropy for `G` with law `Measure.pi (fun _ ↦ stdGaussian E)`. -/
theorem HasLaw.integral_sq_inner_ιMulti_gramSchmidtNormed {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P)
    (hk : k ≤ Module.finrank ℝ E) (ξ : ⋀[ℝ]^k E) :
    ∫ ω, ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (G ω)), ξ⟫_ℝ ^ 2 ∂P =
      ((Module.finrank ℝ E).choose k : ℝ)⁻¹ * ‖ξ‖ ^ 2 := by
  have hf_meas : AEStronglyMeasurable
      (fun g : Fin k → E ↦
        ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g), ξ⟫_ℝ ^ 2)
      (Measure.pi fun _ : Fin k ↦ stdGaussian E) := by
    simpa only [sq] using (integrable_inner_mul_inner_pi_stdGaussian ξ ξ).aestronglyMeasurable
  simpa [Function.comp_def, integral_sq_inner_ιMulti_gramSchmidtNormed_pi_stdGaussian hk ξ]
    using hG.integral_comp hf_meas

/-- Exterior blade second-moment isotropy for an independent `stdGaussian E` family. -/
theorem iIndepFun.integral_sq_inner_ιMulti_gramSchmidtNormed
    {k : ℕ} {G : Fin k → Ω → E} (hindep : iIndepFun G P)
    (hlaw : ∀ i, HasLaw (G i) (stdGaussian E) P)
    (hk : k ≤ Module.finrank ℝ E) (ξ : ⋀[ℝ]^k E) :
    ∫ ω, ⟪exteriorPower.ιMulti ℝ k
      (InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ G i ω)), ξ⟫_ℝ ^ 2 ∂P =
      ((Module.finrank ℝ E).choose k : ℝ)⁻¹ * ‖ξ‖ ^ 2 :=
  (hindep.hasLaw_pi hlaw).integral_sq_inner_ιMulti_gramSchmidtNormed hk ξ

end ExteriorIsotropy

section BetaProductSymmetry

/-- Multiplicative telescoping of Beta laws: if `X ~ betaMeasure a b` and
`Y ~ betaMeasure (a + b) c` are independent (`0 < a`, `0 < b`, `0 < c`), then `X * Y` has law
`betaMeasure a (b + c)`. -/
theorem map_mul_betaMeasure_prod_betaMeasure_add {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((betaMeasure a b).prod (betaMeasure (a + b) c)).map (fun z ↦ z.1 * z.2) =
      betaMeasure a (b + c) := by
  have hab : 0 < a + b := add_pos ha hb
  have hbc : 0 < b + c := add_pos hb hc
  let μa := gammaMeasure a 1; let μb := gammaMeasure b 1; let μc := gammaMeasure c 1
  let f₁ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 / (z.1 + z.2), z.1 + z.2)
  let f₂ : ℝ × ℝ → ℝ := fun z ↦ z.1 / (z.1 + z.2)
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  have hlhs : ((betaMeasure a b).prod (betaMeasure (a + b) c)).map (fun z ↦ z.1 * z.2) =
      ((μa.prod μb).prod μc).map
        (fun p ↦ (p.1.1 / (p.1.1 + p.1.2)) * ((p.1.1 + p.1.2) / (p.1.1 + p.1.2 + p.2))) := by
    have h1 : (betaMeasure a b).prod (betaMeasure (a + b) c) =
        ((betaMeasure a b).prod ((gammaMeasure (a + b) 1).prod μc)).map (Prod.map id f₂) := by
      rw [← Measure.map_prod_map _ _ measurable_id hf₂, Measure.map_id,
        TauCeti.Probability.map_div_add_gammaMeasure hab hc zero_lt_one]
    have h2 :=
      (measurePreserving_prodAssoc (betaMeasure a b) (gammaMeasure (a + b) 1) μc).map_eq.symm
    have h3 : ((betaMeasure a b).prod (gammaMeasure (a + b) 1)).prod μc =
        ((μa.prod μb).prod μc).map (Prod.map f₁ id) := by
      rw [← Measure.map_prod_map _ _ hf₁ measurable_id, Measure.map_id,
        TauCeti.Probability.map_div_add_prod_gammaMeasure ha hb zero_lt_one]
    rw [h1, h2, h3,
      Measure.map_map (measurable_id.prodMap hf₂) MeasurableEquiv.prodAssoc.measurable,
      Measure.map_map ((measurable_id.prodMap hf₂).comp MeasurableEquiv.prodAssoc.measurable)
        (hf₁.prodMap measurable_id),
      Measure.map_map measurable_mul
        (((measurable_id.prodMap hf₂).comp MeasurableEquiv.prodAssoc.measurable).comp
          (hf₁.prodMap measurable_id))]
    rfl
  have hrhs : betaMeasure a (b + c) =
      ((μa.prod μb).prod μc).map (fun p ↦ p.1.1 / (p.1.1 + (p.1.2 + p.2))) := by
    have hconv : gammaMeasure (b + c) 1 = (μb.prod μc).map (fun z : ℝ × ℝ ↦ z.1 + z.2) :=
      (TauCeti.Probability.gammaMeasure_conv_gammaMeasure hb hc zero_lt_one).symm
    have hprod := (Measure.map_prod_map μa (μb.prod μc) measurable_id measurable_add).symm
    rw [Measure.map_id] at hprod
    rw [← TauCeti.Probability.map_div_add_gammaMeasure ha hbc zero_lt_one, hconv, ← hprod,
      Measure.map_map hf₂ (measurable_id.prodMap measurable_add),
      ← (measurePreserving_prodAssoc μa μb μc).map_eq,
      Measure.map_map (hf₂.comp (measurable_id.prodMap measurable_add))
        MeasurableEquiv.prodAssoc.measurable]
    rfl
  rw [hlhs, hrhs]
  refine Measure.map_congr ?_
  have ha_pos := Measure.quasiMeasurePreserving_fst (ν := μb).ae
    (TauCeti.Probability.ae_pos_gammaMeasure a 1)
  have hb_pos := Measure.quasiMeasurePreserving_snd (μ := μa).ae
    (TauCeti.Probability.ae_pos_gammaMeasure b 1)
  filter_upwards [Measure.quasiMeasurePreserving_fst (ν := μc).ae
    ((ha_pos.and hb_pos).mono fun _ hz ↦ (add_pos hz.1 hz.2).ne')] with p hp
  exact (div_mul_div_cancel₀ hp).trans (by rw [add_assoc])

private theorem map_prod_pi_snoc {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) :
    (Measure.pi μ).map (fun b ↦ ∏ i, b i) =
      (((Measure.pi fun i : Fin n ↦ μ i.castSucc).map (fun b ↦ ∏ i, b i)).prod
        (μ (Fin.last n))).map (fun z ↦ z.1 * z.2) := by
  have : ∀ i, SigmaFinite (μ i) := fun i ↦ by have := hprob i; infer_instance
  have : ∀ i : Fin n, SigmaFinite (μ i.castSucc) := fun _ ↦ inferInstance
  have hmp := measurePreserving_piFinSuccAbove μ (Fin.last n)
  simp only [Fin.succAbove_last] at hmp
  have hmeas_init : Measurable fun b : Fin n → ℝ ↦ ∏ i, b i := by fun_prop
  have hmeas_comb : Measurable fun z : ℝ × (Fin n → ℝ) ↦ (∏ i, z.2 i) * z.1 := by fun_prop
  have hcomp : (fun b : Fin (n + 1) → ℝ ↦ ∏ i, b i) =
      (fun z : ℝ × (Fin n → ℝ) ↦ (∏ i, z.2 i) * z.1) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n) := by
    ext b; simp [Fin.prod_univ_castSucc, MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
  have hp : (Measure.pi μ).map (fun b ↦ ∏ i, b i) =
      ((μ (Fin.last n)).prod (Measure.pi fun i : Fin n ↦ μ i.castSucc)).map
        (fun z ↦ (∏ i, z.2 i) * z.1) := by
    conv_lhs => rw [hcomp]
    rw [← Measure.map_map hmeas_comb (MeasurableEquiv.measurable _), hmp.map_eq]
  have hprod := (Measure.map_prod_map (Measure.pi fun i : Fin n ↦ μ i.castSucc) (μ (Fin.last n))
    hmeas_init measurable_id).symm
  rw [Measure.map_id] at hprod
  rw [hp, ← hprod, Measure.map_map measurable_mul (hmeas_init.prodMap measurable_id),
    ← Measure.prod_swap (μ := μ (Fin.last n)) (ν := Measure.pi fun i : Fin n ↦ μ i.castSucc),
    Measure.map_map (measurable_mul.comp (hmeas_init.prodMap measurable_id)) measurable_swap]
  rfl

private theorem map_prod_pi_betaMeasure_chain {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (m : ℕ) :
    (Measure.pi fun j : Fin (m + 1) ↦ betaMeasure (a + (j : ℕ) * d) d).map (fun b ↦ ∏ j, b j) =
      betaMeasure a (((m + 1 : ℕ) : ℝ) * d) := by
  induction m with
  | zero =>
    have : IsProbabilityMeasure (betaMeasure a d) := isProbabilityMeasureBeta ha hd
    have hμ : (fun j : Fin 1 ↦ betaMeasure (a + (j : ℕ) * d) d) = fun _ ↦ betaMeasure a d := by
      funext j; rw [Fin.eq_zero j]; simp
    have hf : (fun b : Fin 1 → ℝ ↦ ∏ j, b j) = fun b ↦ b 0 := by ext b; simp
    simpa [hμ, hf] using (measurePreserving_eval (fun _ : Fin 1 ↦ betaMeasure a d) 0).map_eq
  | succ n ih =>
    rw [map_prod_pi_snoc _ fun _ ↦ isProbabilityMeasureBeta (by positivity) hd]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, map_mul_betaMeasure_prod_betaMeasure_add ha (by positivity) hd]
    congr 1; push_cast; ring

private theorem map_prod_pi_betaMeasure_mul_split {r : ℕ} {a b c : Fin r → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    (((Measure.pi fun i ↦ betaMeasure (a i) (b i)).map (fun x ↦ ∏ i, x i)).prod
      ((Measure.pi fun i ↦ betaMeasure (a i + b i) (c i)).map (fun x ↦ ∏ i, x i))).map
        (fun z ↦ z.1 * z.2) =
      (Measure.pi fun i ↦ betaMeasure (a i) (b i + c i)).map (fun x ↦ ∏ i, x i) := by
  induction r with
  | zero =>
    have hdirac (ν : Fin 0 → Measure ℝ) :
        (Measure.pi ν).map (fun x ↦ ∏ i, x i) = Measure.dirac 1 := by
      have _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ Fin.elim0 i
      have hconst : (fun x : Fin 0 → ℝ ↦ ∏ i, x i) = fun _ ↦ (1 : ℝ) := by ext; simp
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    rw [hdirac, hdirac, hdirac, Measure.dirac_prod_dirac,
      Measure.map_dirac ((1 : ℝ), (1 : ℝ)), mul_one]
  | succ m ih =>
    have hp₁ : ∀ i, IsProbabilityMeasure (betaMeasure (a i) (b i)) :=
      fun i ↦ isProbabilityMeasureBeta (ha i) (hb i)
    have hp₂ : ∀ i, IsProbabilityMeasure (betaMeasure (a i + b i) (c i)) :=
      fun i ↦ isProbabilityMeasureBeta (add_pos (ha i) (hb i)) (hc i)
    have hp₃ : ∀ i, IsProbabilityMeasure (betaMeasure (a i) (b i + c i)) :=
      fun i ↦ isProbabilityMeasureBeta (ha i) (add_pos (hb i) (hc i))
    have : IsProbabilityMeasure (betaMeasure (a (Fin.last m)) (b (Fin.last m))) := hp₁ _
    have : IsProbabilityMeasure
        (betaMeasure (a (Fin.last m) + b (Fin.last m)) (c (Fin.last m))) := hp₂ _
    have : ∀ j : Fin m, IsProbabilityMeasure (betaMeasure (a j.castSucc) (b j.castSucc)) :=
      fun j ↦ hp₁ j.castSucc
    have : ∀ j : Fin m,
        IsProbabilityMeasure (betaMeasure (a j.castSucc + b j.castSucc) (c j.castSucc)) :=
      fun j ↦ hp₂ j.castSucc
    have hreassoc (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂] :
        Measure.mconv (Measure.mconv μ₁ μ₂) (Measure.mconv ν₁ ν₂) =
          Measure.mconv (Measure.mconv μ₁ ν₁) (Measure.mconv μ₂ ν₂) := by
      rw [Measure.mconv_assoc, ← Measure.mconv_assoc μ₂, Measure.mconv_comm μ₂ ν₁,
        Measure.mconv_assoc ν₁, ← Measure.mconv_assoc]
    rw [map_prod_pi_snoc _ hp₁, map_prod_pi_snoc _ hp₂, map_prod_pi_snoc _ hp₃]
    change Measure.mconv (Measure.mconv _ _) (Measure.mconv _ _) = Measure.mconv _ _
    rw [hreassoc]; congr 1
    · exact ih (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) (fun i ↦ hc i.castSucc)
    · exact map_mul_betaMeasure_prod_betaMeasure_add (ha (Fin.last m)) (hb (Fin.last m))
        (hc (Fin.last m))

/-- Symmetry in `(k, r)` of the half-integer Beta-product distribution (`k, r ≥ 1`). -/
theorem map_prod_pi_betaMeasure_comm {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (Measure.pi fun j : Fin k ↦
        betaMeasure (((j : ℕ) + 1 : ℝ) / 2) ((r : ℝ) / 2)).map (fun b ↦ ∏ j, b j) =
      (Measure.pi fun ℓ : Fin r ↦
        betaMeasure (((ℓ : ℕ) + 1 : ℝ) / 2) ((k : ℝ) / 2)).map (fun b ↦ ∏ ℓ, b ℓ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk hr
  induction n with
  | zero =>
    symm
    have hchain := map_prod_pi_betaMeasure_chain (a := 1 / 2) (d := 1 / 2)
      (by positivity) (by positivity) m
    have heq1 : (fun j : Fin (m + 1) ↦ betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (((1 : ℕ) : ℝ) / 2)) =
        fun j : Fin (m + 1) ↦ betaMeasure (1 / 2 + (j : ℕ) * (1 / 2)) (1 / 2) := by
      funext j; exact congrArg₂ betaMeasure (by ring) (by norm_num)
    have heq2 : (Measure.pi fun j : Fin 1 ↦
          betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (((m + 1 : ℕ) : ℝ) / 2)).map (fun b ↦ ∏ j, b j) =
        betaMeasure (1 / 2) (((m + 1 : ℕ) : ℝ) * (1 / 2)) := by
      have h0 := map_prod_pi_betaMeasure_chain (a := 1 / 2) (d := ((m + 1 : ℕ) : ℝ) / 2)
        (by positivity) (by positivity) 0
      have hμ : (fun j : Fin 1 ↦ betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (((m + 1 : ℕ) : ℝ) / 2)) =
          fun j : Fin 1 ↦ betaMeasure (1 / 2 + (j : ℕ) * (((m + 1 : ℕ) : ℝ) / 2))
            (((m + 1 : ℕ) : ℝ) / 2) := by funext j; rw [Fin.eq_zero j]; simp
      rw [hμ, h0]; exact congrArg (betaMeasure (1 / 2)) (by push_cast; ring)
    rw [heq1, hchain, heq2]
  | succ n ih =>
    let k₀ : ℕ := n + 1
    have split_rhs :
        (Measure.pi fun ℓ : Fin (m + 1) ↦
            betaMeasure (((ℓ : ℕ) + 1 : ℝ) / 2) (((k₀ + 1 : ℕ) : ℝ) / 2)).map (fun b ↦ ∏ ℓ, b ℓ) =
        (((Measure.pi fun ℓ : Fin (m + 1) ↦
            betaMeasure (((ℓ : ℕ) + 1 : ℝ) / 2) ((k₀ : ℝ) / 2)).map (fun b ↦ ∏ ℓ, b ℓ)).prod
          ((Measure.pi fun ℓ : Fin (m + 1) ↦
            betaMeasure (((ℓ : ℕ) + 1 : ℝ) / 2 + (k₀ : ℝ) / 2) (1 / 2)).map
              (fun b ↦ ∏ ℓ, b ℓ))).map (fun z ↦ z.1 * z.2) := by
      rw [map_prod_pi_betaMeasure_mul_split (fun _ ↦ by positivity)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)]
      congr 2; funext ℓ; exact congrArg (betaMeasure _) (by push_cast; ring)
    have hchain := map_prod_pi_betaMeasure_chain (a := ((k₀ + 1 : ℕ) : ℝ) / 2) (d := 1 / 2)
      (by positivity) (by positivity) m
    have hchain_eq :
        (Measure.pi fun ℓ : Fin (m + 1) ↦
            betaMeasure (((ℓ : ℕ) + 1 : ℝ) / 2 + (k₀ : ℝ) / 2) (1 / 2)).map (fun b ↦ ∏ ℓ, b ℓ) =
        betaMeasure (((k₀ + 1 : ℕ) : ℝ) / 2) (((m + 1 : ℕ) : ℝ) / 2) := by
      have hμ : (fun ℓ : Fin (m + 1) ↦
            betaMeasure (((ℓ : ℕ) + 1 : ℝ) / 2 + (k₀ : ℝ) / 2) (1 / 2)) =
          fun ℓ : Fin (m + 1) ↦
            betaMeasure (((k₀ + 1 : ℕ) : ℝ) / 2 + (ℓ : ℕ) * (1 / 2)) (1 / 2) := by
        funext ℓ; exact congrArg (fun x ↦ betaMeasure x (1 / 2)) (by push_cast; ring)
      rw [hμ, hchain]; exact congrArg (betaMeasure _) (by push_cast; ring)
    rw [split_rhs, ← ih, hchain_eq,
      map_prod_pi_snoc (fun j : Fin (k₀ + 1) ↦
        betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (((m + 1 : ℕ) : ℝ) / 2))
        (fun _ ↦ isProbabilityMeasureBeta (by positivity) (by positivity))]
    dsimp only [k₀]; simp [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]

end BetaProductSymmetry

section SubspaceOverlapBetaLaw

private theorem gramSchmidt_fin_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (f : Fin (n + 1) → E) : InnerProductSpace.gramSchmidt ℝ f 0 = f 0 := by
  simpa only [bot_eq_zero] using InnerProductSpace.gramSchmidt_bot (𝕜 := ℝ) f

private theorem gramSchmidt_finCons_succ {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (g₀ : E) (g_rest : Fin m → E) (j : Fin m) :
    InnerProductSpace.gramSchmidt ℝ (Fin.cons g₀ g_rest) j.succ =
      ((ℝ ∙ g₀)ᗮ).subtypeₗᵢ
        (InnerProductSpace.gramSchmidt ℝ (((ℝ ∙ g₀)ᗮ).orthogonalProjectionOnto ∘ g_rest) j) := by
  let V₁ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
  let π₁ : E →L[ℝ] V₁ := V₁.orthogonalProjectionOnto
  let ι₁ : V₁ →ₗᵢ[ℝ] E := V₁.subtypeₗᵢ
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [gramSchmidt_def, gramSchmidt_def, Fin.cons_succ, map_sub, map_sum]
    have hsplit :
        (∑ i ∈ Finset.Iio j.succ,
          (ℝ ∙ InnerProductSpace.gramSchmidt ℝ (Fin.cons g₀ g_rest) i).starProjection (g_rest j)) =
        (ℝ ∙ g₀).starProjection (g_rest j) +
        ∑ r ∈ Finset.Iio j,
          (ℝ ∙ InnerProductSpace.gramSchmidt ℝ (Fin.cons g₀ g_rest) r.succ).starProjection
            (g_rest j) := by
      have hbij : Finset.Iio j.succ =
          insert 0 ((Finset.Iio j).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
        ext i; exact Fin.cases (by simp [Fin.succ_pos]) (fun r ↦ by simp [Fin.succ_lt_succ_iff]) i
      rw [hbij, Finset.sum_insert (by simp), Finset.sum_map]; simp [gramSchmidt_fin_zero]
    rw [hsplit, ← sub_sub]
    have hhead : g_rest j - (ℝ ∙ g₀).starProjection (g_rest j) = ι₁ (π₁ (g_rest j)) := by
      change (ContinuousLinearMap.id ℝ E - (ℝ ∙ g₀).starProjection) (g_rest j) =
        V₁.starProjection (g_rest j)
      rw [← Submodule.starProjection_orthogonal]
    rw [hhead]; congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [ih r (Finset.mem_Iio.mp hr)]
    let w : V₁ := InnerProductSpace.gramSchmidt ℝ (π₁ ∘ g_rest) r
    change (ℝ ∙ ι₁ w).starProjection (g_rest j) = ι₁ ((ℝ ∙ w).starProjection (π₁ (g_rest j)))
    rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton, map_smul,
      ι₁.norm_map]
    congr 2
    have horth : ⟪ι₁ w, (ℝ ∙ g₀).starProjection (g_rest j)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) w.2
    conv_lhs =>
      rw [← Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ g₀) (g_rest j)]
    rw [inner_add_right, horth, zero_add]; rfl

private theorem gramSchmidtNormed_finCons_succ {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (g₀ : E) (g_rest : Fin m → E) (j : Fin m) :
    InnerProductSpace.gramSchmidtNormed ℝ (Fin.cons g₀ g_rest) j.succ =
      ((ℝ ∙ g₀)ᗮ).subtypeₗᵢ
        (InnerProductSpace.gramSchmidtNormed ℝ
          (((ℝ ∙ g₀)ᗮ).orthogonalProjectionOnto ∘ g_rest) j) := by
  rw [gramSchmidtNormed_eq_inv_norm_smul, gramSchmidtNormed_eq_inv_norm_smul,
    gramSchmidt_finCons_succ, map_smul, LinearIsometry.norm_map]

private theorem map_div_norm_sq_starProjection_stdGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (U : Submodule ℝ E)
    (hU_pos : 1 ≤ Module.finrank ℝ U) (hU_lt : Module.finrank ℝ U < Module.finrank ℝ E) :
    (stdGaussian E).map (fun x ↦ ‖U.starProjection x‖ ^ 2 / ‖x‖ ^ 2) =
      betaMeasure ((Module.finrank ℝ U : ℝ) / 2)
        (((Module.finrank ℝ E - Module.finrank ℝ U : ℕ) : ℝ) / 2) := by
  have hadd := Submodule.finrank_add_finrank_orthogonal U
  have hperp_eq : Module.finrank ℝ Uᗮ = Module.finrank ℝ E - Module.finrank ℝ U := by omega
  have hsub_rpos : (0 : ℝ) < (Module.finrank ℝ E - Module.finrank ℝ U : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hU_lt)
  have hU_rpos : (0 : ℝ) < Module.finrank ℝ U := Nat.cast_pos.mpr hU_pos
  let K : Bool → Submodule ℝ E := fun b ↦ if b then U else Uᗮ
  have hK_ortho : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij
    cases i <;> cases j
    · exact False.elim (hij rfl)
    · exact Submodule.isOrtho_orthogonal_left U
    · exact Submodule.isOrtho_orthogonal_right U
    · exact False.elim (hij rfl)
  have hindepFam :=
    TauCeti.Probability.iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian K hK_ortho
  have hindep : IndepFun (fun x : E ↦ ‖U.orthogonalProjectionOnto x‖ ^ 2)
      (fun x : E ↦ ‖Uᗮ.orthogonalProjectionOnto x‖ ^ 2) (stdGaussian E) := by
    simpa [K] using hindepFam.indepFun (by decide : true ≠ false)
  have hlaw_U : HasLaw (fun x : E ↦ ‖U.orthogonalProjectionOnto x‖ ^ 2)
      (gammaMeasure ((Module.finrank ℝ U : ℝ) / 2) (1 / 2)) (stdGaussian E) :=
    ⟨by fun_prop, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hU_rpos ▸
      Submodule.map_norm_sq_starProjection_stdGaussian U⟩
  have hlaw_perp : HasLaw (fun x : E ↦ ‖Uᗮ.orthogonalProjectionOnto x‖ ^ 2)
      (gammaMeasure (((Module.finrank ℝ E - Module.finrank ℝ U : ℕ) : ℝ) / 2) (1 / 2))
      (stdGaussian E) := by
    refine ⟨by fun_prop, ?_⟩
    have h := Submodule.map_norm_sq_starProjection_stdGaussian Uᗮ
    rwa [hperp_eq, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hsub_rpos] at h
  have hbeta := TauCeti.Probability.hasLaw_div_add_gammaMeasure_of_indepFun
    (half_pos hU_rpos) (half_pos hsub_rpos) (by positivity) hindep hlaw_U hlaw_perp
  have hpyth : (fun x : E ↦ ‖U.starProjection x‖ ^ 2 / ‖x‖ ^ 2) =
      fun x : E ↦ ‖U.orthogonalProjectionOnto x‖ ^ 2 /
        (‖U.orthogonalProjectionOnto x‖ ^ 2 + ‖Uᗮ.orthogonalProjectionOnto x‖ ^ 2) := by
    ext x
    have hsum : ‖x‖ ^ 2 = ‖U.starProjection x‖ ^ 2 + ‖Uᗮ.starProjection x‖ ^ 2 := by
      conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := U) x]
      rw [norm_add_sq_real,
        Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem U x)
          (Submodule.starProjection_apply_mem Uᗮ x)]
      ring
    rw [hsum]; simp
  exact hpyth ▸ hbeta.map_eq

private theorem sq_inner_ιMulti_eq_of_orthonormal_same_span {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {u u' : Fin n → E} (q : Fin n → E) (hu : Orthonormal ℝ u) (hu' : Orthonormal ℝ u')
    (hspan : Submodule.span ℝ (Set.range u') = Submodule.span ℝ (Set.range u)) :
    ⟪exteriorPower.ιMulti ℝ n q, exteriorPower.ιMulti ℝ n u⟫_ℝ ^ 2 =
      ⟪exteriorPower.ιMulti ℝ n q, exteriorPower.ιMulti ℝ n u'⟫_ℝ ^ 2 := by
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  have hu'_mem (i : Fin n) : u' i ∈ U := by
    change u' i ∈ Submodule.span ℝ (Set.range u); rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  let u_sub : Fin n → U := fun i ↦ ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
  let u'_sub : Fin n → U := fun i ↦ ⟨u' i, hu'_mem i⟩
  have hu'_orth_sub : Orthonormal ℝ u'_sub := ⟨fun i ↦ hu'.1 i, fun {_ _} hij ↦ hu'.2 hij⟩
  have hspan_sub : Submodule.span ℝ (Set.range u'_sub) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hu'_orth_sub.linearIndependent).trans
      (finrank_span_eq_card hu.linearIndependent).symm)
  let B₀ : OrthonormalBasis (Fin n) ℝ U := OrthonormalBasis.mkOfOrthogonalEqBot hu'_orth_sub
    (by rw [hspan_sub, Submodule.top_orthogonal_eq_bot])
  have hB₀_apply (j : Fin n) : (B₀ j : E) = u' j := by simp [B₀, u'_sub]
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i r ↦ ⟪u' r, u i⟫_ℝ
  have hu_exp (i : Fin n) : u i = ∑ r : Fin n, C i r • u' r := by
    simpa [map_sum, hB₀_apply, C, u_sub] using
      congrArg (Submodule.subtype U) (B₀.sum_repr' (u_sub i)).symm
  have hC_orth : C * C.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, C, Matrix.one_apply]
    have hinner : ⟪u_sub i, u_sub j⟫_ℝ = ∑ r : Fin n, ⟪B₀ r, u_sub i⟫_ℝ * ⟪B₀ r, u_sub j⟫_ℝ := by
      conv_lhs => rw [← B₀.sum_repr' (u_sub i)]
      rw [sum_inner]; exact Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_smul_left]
    have hdelta : ⟪u_sub i, u_sub j⟫_ℝ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [u_sub, hu.1 i]
      · simp [u_sub, hu.2 hij, hij]
    rw [← hdelta, hinner]; exact Finset.sum_congr rfl fun r _ ↦ by simp [hB₀_apply, u_sub]
  have hdetC_sq : C.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hC_orth
    rwa [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_one] at h
  rw [exteriorPower.inner_ιMulti_ιMulti, exteriorPower.inner_ιMulti_ιMulti]
  have hmat : (Matrix.of fun i j : Fin n ↦ ⟪q j, u i⟫_ℝ) =
      C * (Matrix.of fun r j : Fin n ↦ ⟪q j, u' r⟫_ℝ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, hu_exp i, inner_sum, inner_smul_right]
  rw [hmat, Matrix.det_mul, mul_pow, hdetC_sq, one_mul]

private theorem sq_inner_ιMulti_gramSchmidt_finCons_factor {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {u : Fin (m + 1) → E} (hu : Orthonormal ℝ u)
    {g₀ : E} (hg₀ : (Submodule.span ℝ (Set.range u)).starProjection g₀ ≠ 0) :
    ∃ v' : Fin m → (ℝ ∙ g₀)ᗮ, Orthonormal ℝ v' ∧ ∀ g_rest : Fin m → E,
      ⟪exteriorPower.ιMulti ℝ (m + 1)
          (InnerProductSpace.gramSchmidtNormed ℝ (Fin.cons g₀ g_rest)),
        exteriorPower.ιMulti ℝ (m + 1) u⟫_ℝ ^ 2 =
      (‖(Submodule.span ℝ (Set.range u)).starProjection g₀‖ ^ 2 / ‖g₀‖ ^ 2) *
      ⟪exteriorPower.ιMulti ℝ m (InnerProductSpace.gramSchmidtNormed ℝ
          (((ℝ ∙ g₀)ᗮ).orthogonalProjectionOnto ∘ g_rest)),
        exteriorPower.ιMulti ℝ m v'⟫_ℝ ^ 2 := by
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  let V₁ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hg₀ (by simp [h0])
  let q₀ : E := ‖g₀‖⁻¹ • g₀; let w₀ : E := U.starProjection q₀
  have hw₀_eq : w₀ = ‖g₀‖⁻¹ • U.starProjection g₀ := by simp [w₀, q₀, map_smul]
  have hw₀_ne : w₀ ≠ 0 := hw₀_eq ▸ smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hg₀_ne)) hg₀
  let u'₀ : E := ‖w₀‖⁻¹ • w₀
  have hu'₀_mem : u'₀ ∈ U := Submodule.smul_mem U _ (Submodule.starProjection_apply_mem U q₀)
  have hu'₀_norm : ‖u'₀‖ = 1 := norm_smul_inv_norm hw₀_ne
  let φ : U →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ⟪(y : E), u'₀⟫_ℝ, map_add' := fun x y ↦ inner_add_left _ _ _,
      map_smul' := fun c x ↦ by simp [real_inner_smul_left] }
  have hφ_surj : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr fun r ↦
    ⟨r • ⟨u'₀, hu'₀_mem⟩, by
      change ⟪r • u'₀, u'₀⟫_ℝ = r
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu'₀_norm, one_pow, mul_one]⟩
  have hker_mem (y : U) : y ∈ LinearMap.ker φ ↔ (y : E) ∈ V₁ := by
    change ⟪(y : E), u'₀⟫_ℝ = 0 ↔ (y : E) ∈ (ℝ ∙ g₀)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [u'₀, inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero, hw₀_ne, false_or]
    have hy : ⟪(y : E), w₀⟫_ℝ = ⟪(y : E), q₀⟫_ℝ := by
      have horth := Submodule.starProjection_inner_eq_zero q₀ (y : E) y.2
      rw [inner_sub_left, sub_eq_zero] at horth; simpa [w₀, real_inner_comm] using horth.symm
    rw [hy]; simp [q₀, inner_smul_right, hg₀_ne, real_inner_comm]
  have hmap_ker : Submodule.map U.subtype (LinearMap.ker φ) = U ⊓ V₁ := by
    ext x; simp only [Submodule.mem_map, Submodule.subtype_apply, Submodule.mem_inf]
    exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ ⟨y.2, (hker_mem y).mp hy⟩,
      fun ⟨hxU, hxV⟩ ↦ ⟨⟨x, hxU⟩, (hker_mem ⟨x, hxU⟩).mpr hxV, rfl⟩⟩
  have hfinrank_UV : Module.finrank ℝ ↥(U ⊓ V₁) = m := by
    have hU_dim : Module.finrank ℝ U = m + 1 := by
      simpa using finrank_span_eq_card hu.linearIndependent
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_self, hU_dim] at hrn
    rw [← hmap_ker, Submodule.finrank_map_subtype_eq]; omega
  let b_UV : OrthonormalBasis (Fin m) ℝ ↥(U ⊓ V₁) :=
    (stdOrthonormalBasis ℝ ↥(U ⊓ V₁)).reindex (finCongr hfinrank_UV)
  let v' : Fin m → V₁ := fun r ↦ ⟨(b_UV r : E), (b_UV r).2.2⟩
  have hv'_orth : Orthonormal ℝ v' :=
    ⟨fun r ↦ b_UV.orthonormal.1 r, fun {_ _} hij ↦ b_UV.orthonormal.2 hij⟩
  refine ⟨v', hv'_orth, fun g_rest ↦ ?_⟩
  let u' : Fin (m + 1) → E := Fin.cons u'₀ (fun r ↦ (v' r : E))
  have hu'_orth : Orthonormal ℝ u' := by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun c ↦ ?_) j
    · simp [u', hu'₀_norm]
    · have h0 : ⟪(b_UV c : E), u'₀⟫_ℝ = 0 :=
        LinearMap.mem_ker.mp ((hker_mem ⟨(b_UV c : E), (b_UV c).2.1⟩).mpr (b_UV c).2.2)
      change ⟪u'₀, (b_UV c : E)⟫_ℝ = if (0 : Fin (m + 1)) = c.succ then 1 else 0
      rw [one_ne_zero.ite_eq_right_iff.mpr (Fin.succ_ne_zero c).symm, real_inner_comm]; exact h0
    · have h0 : ⟪(b_UV r : E), u'₀⟫_ℝ = 0 :=
        LinearMap.mem_ker.mp ((hker_mem ⟨(b_UV r : E), (b_UV r).2.1⟩).mpr (b_UV r).2.2)
      change ⟪(b_UV r : E), u'₀⟫_ℝ = if r.succ = (0 : Fin (m + 1)) then 1 else 0
      rw [one_ne_zero.ite_eq_right_iff.mpr (Fin.succ_ne_zero r)]; exact h0
    · change ⟪v' r, v' c⟫_ℝ = if (r.succ : Fin (m + 1)) = c.succ then 1 else 0
      simpa only [Fin.succ_inj] using orthonormal_iff_ite.mp hv'_orth r c
  have hspan_u' : Submodule.span ℝ (Set.range u') = U := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
      ((finrank_span_eq_card hu'_orth.linearIndependent).trans
        (finrank_span_eq_card hu.linearIndependent).symm)
    rintro x ⟨i, rfl⟩; exact Fin.cases hu'₀_mem (fun r ↦ (b_UV r).2.1) i
  let q : Fin (m + 1) → E := InnerProductSpace.gramSchmidtNormed ℝ (Fin.cons g₀ g_rest)
  rw [sq_inner_ιMulti_eq_of_orthonormal_same_span q hu hu'_orth hspan_u',
    exteriorPower.inner_ιMulti_ιMulti]
  have hq0 : q 0 = q₀ := by simp [q, q₀, gramSchmidtNormed_eq_inv_norm_smul, gramSchmidt_fin_zero]
  have hcol0 (r : Fin m) : ⟪q 0, u' r.succ⟫_ℝ = 0 := by
    rw [hq0]; simpa [u', v', q₀, real_inner_smul_left, hg₀_ne] using
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b_UV r).2.2
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.succAbove_zero]
    rw [mul_pow]; congr 1
    · have h00 : ⟪q 0, u' 0⟫_ℝ = ‖w₀‖ := by
        rw [hq0]
        have horth := Submodule.starProjection_inner_eq_zero q₀ u'₀ hu'₀_mem
        rw [inner_sub_left, sub_eq_zero] at horth
        change ⟪q₀, u'₀⟫_ℝ = ‖w₀‖; rw [horth]; change ⟪w₀, ‖w₀‖⁻¹ • w₀⟫_ℝ = ‖w₀‖
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne), one_mul]
      rw [h00, hw₀_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow,
        div_eq_inv_mul]
    · have hsub : (Matrix.of fun i j : Fin (m + 1) ↦ ⟪q j, u' i⟫_ℝ).submatrix Fin.succ Fin.succ =
          Matrix.of fun r c : Fin m ↦ ⟪InnerProductSpace.gramSchmidtNormed ℝ
            (((ℝ ∙ g₀)ᗮ).orthogonalProjectionOnto ∘ g_rest) c, v' r⟫_ℝ := by
        ext r c
        simp only [Matrix.submatrix_apply, Matrix.of_apply, u', Fin.cons_succ, q,
          gramSchmidtNormed_finCons_succ]
        rfl
      rw [hsub, ← exteriorPower.inner_ιMulti_ιMulti]
  · intro i _ hi0; obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hi0; simp [Matrix.of_apply, hcol0 r]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ 0))

/-- Exact `k`-factor Beta-product law of the squared subspace overlap on the canonical Gaussian
product space (Rouault 2007, Prop. 2.1; Muirhead 1982, Thm. 3.3.4). -/
theorem map_sq_inner_ιMulti_gramSchmidtNormed_pi_stdGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < Module.finrank ℝ E)
    {u : Fin k → E} (hu : Orthonormal ℝ u) :
    ((Measure.pi fun _ : Fin k ↦ stdGaussian E).map
      fun g ↦ ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
                exteriorPower.ιMulti ℝ k u⟫_ℝ ^ 2) =
    (Measure.pi fun j : Fin k ↦ betaMeasure (((j : ℕ) + 1 : ℝ) / 2)
      (((Module.finrank ℝ E - k : ℕ) : ℝ) / 2)).map (fun b ↦ ∏ j, b j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk_pos
  induction d generalizing E with
  | zero =>
    let U : Submodule ℝ E := ℝ ∙ u 0
    have hu0_ne : u 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu.1 0]; exact one_ne_zero)
    have hU_dim : Module.finrank ℝ U = 1 := finrank_span_singleton hu0_ne
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ stdGaussian E) 0
    let quot : E → ℝ := fun x ↦ ‖U.starProjection x‖ ^ 2 / ‖x‖ ^ 2
    have hquot_meas : Measurable quot := by fun_prop
    have hf_eq : (fun g : Fin 1 → E ↦
        ⟪exteriorPower.ιMulti ℝ 1 (InnerProductSpace.gramSchmidtNormed ℝ g),
          exteriorPower.ιMulti ℝ 1 u⟫_ℝ ^ 2) = quot ∘ Function.eval 0 := by
      ext g
      simp [quot, Function.eval, exteriorPower.inner_ιMulti_ιMulti,
        gramSchmidtNormed_eq_inv_norm_smul, gramSchmidt_fin_zero, real_inner_smul_left, mul_pow,
        inv_pow, U, Submodule.starProjection_singleton, hu.1 0, norm_smul, Real.norm_eq_abs,
        sq_abs, real_inner_comm (u 0), div_eq_inv_mul]
    rw [hf_eq, ← Measure.map_map hquot_meas (measurable_pi_apply 0), hmp.map_eq,
      map_div_norm_sq_starProjection_stdGaussian U (by omega) (by omega), hU_dim]
    have hsub_rpos : (0 : ℝ) < (Module.finrank ℝ E - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have h0 := map_prod_pi_betaMeasure_chain (a := 1 / 2)
      (d := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2) (by positivity) (half_pos hsub_rpos) 0
    have hμ : (fun j : Fin 1 ↦
          betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2)) =
        fun j : Fin 1 ↦ betaMeasure (1 / 2 + (j : ℕ) * (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2))
          (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2) := by funext j; rw [Fin.eq_zero j]; simp
    rw [hμ, h0]; congr 1 <;> norm_num
  | succ n ih =>
    let m : ℕ := n + 1
    let p : ℕ := Module.finrank ℝ E
    let U : Submodule ℝ E := Submodule.span ℝ (Set.range u)
    have hU_dim : Module.finrank ℝ U = m + 1 := by
      simpa [m] using finrank_span_eq_card hu.linearIndependent
    let ν_tail : Measure ℝ := (Measure.pi fun j : Fin m ↦
      betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (((p - (m + 1) : ℕ) : ℝ) / 2)).map (fun b ↦ ∏ j, b j)
    let ν_top : Measure ℝ := betaMeasure (((m + 1 : ℕ) : ℝ) / 2) (((p - (m + 1) : ℕ) : ℝ) / 2)
    have hp_rpos : (0 : ℝ) < (p - (m + 1) : ℕ) := Nat.cast_pos.mpr (by dsimp only [p, m]; omega)
    have : ∀ j : Fin m, IsProbabilityMeasure
        (betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (((p - (m + 1) : ℕ) : ℝ) / 2)) :=
      fun _ ↦ isProbabilityMeasureBeta (by positivity) (half_pos hp_rpos)
    have : SFinite ν_tail := by dsimp only [ν_tail]; infer_instance
    have hmp_cons := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ stdGaussian E) 0).symm
    let F : (Fin (m + 1) → E) → ℝ := fun g ↦
      ⟪exteriorPower.ιMulti ℝ (m + 1) (InnerProductSpace.gramSchmidtNormed ℝ g),
        exteriorPower.ιMulti ℝ (m + 1) u⟫_ℝ ^ 2
    have hF_meas : Measurable F :=
      (((continuous_id.inner continuous_const).pow 2).comp_stronglyMeasurable
        (stronglyMeasurable_ιMulti_gramSchmidtNormed (E := E) (k := m + 1)
          measurable_id)).measurable
    have hae_proj : ∀ᵐ g₀ ∂stdGaussian E, U.starProjection g₀ ≠ 0 := by
      have hpos : (0 : ℝ) < (Module.finrank ℝ U : ℝ) := by rw [hU_dim]; positivity
      have hae_chi := Submodule.map_norm_sq_starProjection_stdGaussian U ▸
        TauCeti.Probability.ae_pos_chiSquaredMeasure hpos
      filter_upwards [ae_of_ae_map (by fun_prop) hae_chi] with g₀ hg₀ h0; simp [h0] at hg₀
    refine Measure.ext fun S hS ↦ ?_
    have hg : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hS
    let e_cons := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0).symm
    have hpre : MeasurableSet ((F ∘ e_cons) ⁻¹' S) :=
      MeasurableSet.preimage hS (hF_meas.comp e_cons.measurable)
    change ((Measure.pi fun _ : Fin (m + 1) ↦ stdGaussian E).map F) S = _
    rw [← hmp_cons.map_eq, Measure.map_map hF_meas e_cons.measurable,
      Measure.map_apply (hF_meas.comp e_cons.measurable) hS, ← lintegral_indicator_one hpre,
      lintegral_prod (((F ∘ e_cons) ⁻¹' S).indicator 1)
        (measurable_const.indicator hpre).aemeasurable]
    have hfiber : ∀ᵐ g₀ ∂stdGaussian E,
        (∫⁻ g_rest, ((F ∘ e_cons) ⁻¹' S).indicator 1 (g₀, g_rest)
          ∂(Measure.pi fun _ : Fin m ↦ stdGaussian E)) =
        ∫⁻ y, S.indicator 1 ((‖U.starProjection g₀‖ ^ 2 / ‖g₀‖ ^ 2) * y) ∂ν_tail := by
      filter_upwards [hae_proj] with g₀ hg₀
      obtain ⟨v', hv'_orth, hfac⟩ := sq_inner_ιMulti_gramSchmidt_finCons_factor hu hg₀
      have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hg₀ (by simp [h0])
      let V₁ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
      have hV₁_dim : Module.finrank ℝ V₁ = p - 1 := by
        have hadd : Module.finrank ℝ (ℝ ∙ g₀) + Module.finrank ℝ V₁ = p :=
          Submodule.finrank_add_finrank_orthogonal (ℝ ∙ g₀)
        have h1 : Module.finrank ℝ (ℝ ∙ g₀) = 1 := finrank_span_singleton hg₀_ne
        omega
      have hm_lt_V₁ : m < Module.finrank ℝ V₁ := by dsimp only [p, m] at hk_lt hV₁_dim ⊢; omega
      have hsub_eq : Module.finrank ℝ V₁ - m = p - (m + 1) := by omega
      let π_vec : (Fin m → E) → Fin m → V₁ := fun g_rest j ↦ V₁.orthogonalProjectionOnto (g_rest j)
      have hπ_meas : Measurable π_vec := measurable_pi_iff.mpr fun j ↦
        V₁.orthogonalProjectionOnto.continuous.measurable.comp (measurable_pi_apply j)
      have hproj_pi : (Measure.pi fun _ : Fin m ↦ stdGaussian E).map π_vec =
          Measure.pi fun _ : Fin m ↦ stdGaussian V₁ := by
        rw [Measure.pi_map_pi fun _ ↦
          V₁.orthogonalProjectionOnto.continuous.measurable.aemeasurable]
        simp [Submodule.map_orthogonalProjectionOnto_stdGaussian]
      let F_V₁ : (Fin m → V₁) → ℝ := fun g' ↦
        ⟪exteriorPower.ιMulti ℝ m (InnerProductSpace.gramSchmidtNormed ℝ g'),
          exteriorPower.ιMulti ℝ m v'⟫_ℝ ^ 2
      have hF_V₁_meas : Measurable F_V₁ :=
        (((continuous_id.inner continuous_const).pow 2).comp_stronglyMeasurable
          (stronglyMeasurable_ιMulti_gramSchmidtNormed (E := V₁) (k := m)
            measurable_id)).measurable
      have hih : (Measure.pi fun _ : Fin m ↦ stdGaussian V₁).map F_V₁ = ν_tail := by
        dsimp only [F_V₁, ν_tail]; rw [← hsub_eq]; exact ih hm_lt_V₁ hv'_orth
      have hpush : (Measure.pi fun _ : Fin m ↦ stdGaussian E).map (F_V₁ ∘ π_vec) = ν_tail := by
        rw [← Measure.map_map hF_V₁_meas hπ_meas, hproj_pi, hih]
      let c₀ : ℝ := ‖U.starProjection g₀‖ ^ 2 / ‖g₀‖ ^ 2
      have hc₀_meas : Measurable (fun y : ℝ ↦ S.indicator 1 (c₀ * y)) :=
        hg.comp (measurable_const.mul measurable_id)
      have hint_eq :
          (∫⁻ g_rest, ((F ∘ e_cons) ⁻¹' S).indicator 1 (g₀, g_rest)
            ∂(Measure.pi fun _ : Fin m ↦ stdGaussian E)) =
          ∫⁻ g_rest, S.indicator 1 (c₀ * (F_V₁ ∘ π_vec) g_rest)
            ∂(Measure.pi fun _ : Fin m ↦ stdGaussian E) := by
        refine lintegral_congr fun g_rest ↦ ?_
        change S.indicator 1 (F (e_cons (g₀, g_rest))) = _
        dsimp only [F, e_cons]
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, hfac g_rest]; rfl
      rw [hint_eq, ← hpush, lintegral_map hc₀_meas (hF_V₁_meas.comp hπ_meas)]
    rw [lintegral_congr_ae hfiber]
    let qU : E → ℝ := fun g₀ ↦ ‖U.starProjection g₀‖ ^ 2 / ‖g₀‖ ^ 2
    have hqU_meas : Measurable qU := by fun_prop
    have htop_law : (stdGaussian E).map qU = ν_top := by
      simpa [qU, ν_top, hU_dim, p] using
        map_div_norm_sq_starProjection_stdGaussian U (by omega) (by omega)
    have hker_meas : Measurable (fun x : ℝ ↦ ∫⁻ y, S.indicator 1 (x * y) ∂ν_tail) :=
      Measurable.lintegral_prod_right' (hg.comp measurable_mul)
    change (∫⁻ g₀, (∫⁻ y, S.indicator 1 (qU g₀ * y) ∂ν_tail) ∂stdGaussian E) = _
    rw [← lintegral_map hker_meas hqU_meas, htop_law]
    have hrhs_eq :
        (Measure.pi fun j : Fin (m + 1) ↦
          betaMeasure (((j : ℕ) + 1 : ℝ) / 2)
            (((Module.finrank ℝ E - (n + 1).succ : ℕ) : ℝ) / 2)).map (fun b ↦ ∏ j, b j) =
        (ν_tail.prod ν_top).map (fun z ↦ z.1 * z.2) := by
      simpa [ν_tail, ν_top, p, m, Fin.val_castSucc, Fin.val_last] using
        map_prod_pi_snoc (fun j : Fin (m + 1) ↦
          betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (((p - (m + 1) : ℕ) : ℝ) / 2))
          (fun _ ↦ isProbabilityMeasureBeta (by positivity) (half_pos hp_rpos))
    have : SFinite ν_top := by
      have := isProbabilityMeasureBeta (α := ((m + 1 : ℕ) : ℝ) / 2)
        (β := ((p - (m + 1) : ℕ) : ℝ) / 2) (by positivity) (half_pos hp_rpos)
      dsimp only [ν_top]; infer_instance
    rw [hrhs_eq, Measure.map_apply measurable_mul hS,
      ← lintegral_indicator_one (MeasurableSet.preimage hS measurable_mul),
      show ((fun z : ℝ × ℝ ↦ z.1 * z.2) ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞) =
          S.indicator 1 ∘ fun p : ℝ × ℝ ↦ p.1 * p.2 from rfl,
      lintegral_prod_symm _ (hg.comp measurable_mul).aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by simp [mul_comm]

/-- Reduced `r = min k (p - k)` Beta-product law of the squared subspace overlap on the canonical
Gaussian product space (`1 ≤ k < p = Module.finrank ℝ E`, `Orthonormal ℝ u`). -/
theorem map_sq_inner_ιMulti_gramSchmidtNormed_pi_stdGaussian_min {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < Module.finrank ℝ E)
    {u : Fin k → E} (hu : Orthonormal ℝ u) :
    ((Measure.pi fun _ : Fin k ↦ stdGaussian E).map
      fun g ↦ ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
                exteriorPower.ιMulti ℝ k u⟫_ℝ ^ 2) =
    (Measure.pi fun j : Fin (min k (Module.finrank ℝ E - k)) ↦
      betaMeasure (((j : ℕ) + 1 : ℝ) / 2)
        (((Module.finrank ℝ E - min k (Module.finrank ℝ E - k) : ℕ) : ℝ) / 2)).map
      (fun b ↦ ∏ j, b j) := by
  rw [map_sq_inner_ιMulti_gramSchmidtNormed_pi_stdGaussian hk_pos hk_lt hu]
  let p := Module.finrank ℝ E
  have hcongr : ∀ {m₁ m₂ : ℕ} (_ : m₁ = m₂) {β₁ β₂ : ℝ} (_ : β₁ = β₂),
      (Measure.pi fun j : Fin m₁ ↦ betaMeasure (((j : ℕ) + 1 : ℝ) / 2) β₁).map
        (fun b ↦ ∏ j, b j) =
      (Measure.pi fun j : Fin m₂ ↦ betaMeasure (((j : ℕ) + 1 : ℝ) / 2) β₂).map
        (fun b ↦ ∏ j, b j) := by rintro m₁ _ rfl β₁ _ rfl; rfl
  by_cases hle : k ≤ p - k
  · have hmin : min k (p - k) = k := Nat.min_eq_left hle
    exact hcongr hmin.symm (by rw [hmin])
  · have hmin : min k (p - k) = p - k := Nat.min_eq_right (by omega)
    have hsub : p - (p - k) = k := Nat.sub_sub_self hk_lt.le
    exact (map_prod_pi_betaMeasure_comm hk_pos (by omega : 1 ≤ p - k)).trans
      (hcongr hmin.symm (by rw [hmin, hsub]))

section ProbabilitySpace

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact `k`-factor Beta-product law of squared subspace overlap (Rouault 2007, Prop. 2.1). -/
theorem HasLaw.hasLaw_sq_inner_ιMulti_gramSchmidtNormed {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P)
    (hk_pos : 1 ≤ k) (hk_lt : k < Module.finrank ℝ E) {u : Fin k → E} (hu : Orthonormal ℝ u) :
    HasLaw
      (fun ω ↦ ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (G ω)),
                exteriorPower.ιMulti ℝ k u⟫_ℝ ^ 2)
      ((Measure.pi fun j : Fin k ↦ betaMeasure (((j : ℕ) + 1 : ℝ) / 2)
        (((Module.finrank ℝ E - k : ℕ) : ℝ) / 2)).map (fun b ↦ ∏ j, b j)) P := by
  have hmeas : Measurable fun g : Fin k → E ↦
      ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ g),
        exteriorPower.ιMulti ℝ k u⟫_ℝ ^ 2 :=
    (((continuous_id.inner continuous_const).pow 2).comp_stronglyMeasurable
      (stronglyMeasurable_ιMulti_gramSchmidtNormed (E := E) (k := k) measurable_id)).measurable
  exact (HasLaw.mk hmeas.aemeasurable
    (map_sq_inner_ιMulti_gramSchmidtNormed_pi_stdGaussian hk_pos hk_lt hu)).fun_comp hG

/-- Reduced `r = min k (p - k)` Beta-product law of squared subspace overlap. -/
theorem HasLaw.hasLaw_sq_inner_ιMulti_gramSchmidtNormed_min {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P)
    (hk_pos : 1 ≤ k) (hk_lt : k < Module.finrank ℝ E) {u : Fin k → E} (hu : Orthonormal ℝ u) :
    HasLaw
      (fun ω ↦ ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (G ω)),
                exteriorPower.ιMulti ℝ k u⟫_ℝ ^ 2)
      ((Measure.pi fun j : Fin (min k (Module.finrank ℝ E - k)) ↦
        betaMeasure (((j : ℕ) + 1 : ℝ) / 2)
          (((Module.finrank ℝ E - min k (Module.finrank ℝ E - k) : ℕ) : ℝ) / 2)).map
        (fun b ↦ ∏ j, b j)) P := by
  have h := hG.hasLaw_sq_inner_ιMulti_gramSchmidtNormed hk_pos hk_lt hu
  rwa [← map_sq_inner_ιMulti_gramSchmidtNormed_pi_stdGaussian hk_pos hk_lt hu,
    map_sq_inner_ιMulti_gramSchmidtNormed_pi_stdGaussian_min hk_pos hk_lt hu] at h

/-- Exact `k`-factor Beta-product law for an independent `stdGaussian E` family. -/
theorem iIndepFun.hasLaw_sq_inner_ιMulti_gramSchmidtNormed
    {k : ℕ} {G : Fin k → Ω → E} (hindep : iIndepFun G P)
    (hlaw : ∀ i, HasLaw (G i) (stdGaussian E) P)
    (hk_pos : 1 ≤ k) (hk_lt : k < Module.finrank ℝ E) {u : Fin k → E} (hu : Orthonormal ℝ u) :
    HasLaw
      (fun ω ↦ ⟪exteriorPower.ιMulti ℝ k
                  (InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ G i ω)),
                exteriorPower.ιMulti ℝ k u⟫_ℝ ^ 2)
      ((Measure.pi fun j : Fin k ↦ betaMeasure (((j : ℕ) + 1 : ℝ) / 2)
        (((Module.finrank ℝ E - k : ℕ) : ℝ) / 2)).map (fun b ↦ ∏ j, b j)) P :=
  (hindep.hasLaw_pi hlaw).hasLaw_sq_inner_ιMulti_gramSchmidtNormed hk_pos hk_lt hu

/-- Reduced `r = min k (p - k)` Beta-product law for an independent `stdGaussian E` family. -/
theorem iIndepFun.hasLaw_sq_inner_ιMulti_gramSchmidtNormed_min
    {k : ℕ} {G : Fin k → Ω → E} (hindep : iIndepFun G P)
    (hlaw : ∀ i, HasLaw (G i) (stdGaussian E) P)
    (hk_pos : 1 ≤ k) (hk_lt : k < Module.finrank ℝ E) {u : Fin k → E} (hu : Orthonormal ℝ u) :
    HasLaw
      (fun ω ↦ ⟪exteriorPower.ιMulti ℝ k
                  (InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ G i ω)),
                exteriorPower.ιMulti ℝ k u⟫_ℝ ^ 2)
      ((Measure.pi fun j : Fin (min k (Module.finrank ℝ E - k)) ↦
        betaMeasure (((j : ℕ) + 1 : ℝ) / 2)
          (((Module.finrank ℝ E - min k (Module.finrank ℝ E - k) : ℕ) : ℝ) / 2)).map
        (fun b ↦ ∏ j, b j)) P :=
  (hindep.hasLaw_pi hlaw).hasLaw_sq_inner_ιMulti_gramSchmidtNormed_min hk_pos hk_lt hu

/-- Matrix-determinant (`Wilks' Lambda`) `k`-factor Beta-product law. -/
theorem HasLaw.hasLaw_sq_det_inner_gramSchmidtNormed {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P)
    (hk_pos : 1 ≤ k) (hk_lt : k < Module.finrank ℝ E) {u : Fin k → E} (hu : Orthonormal ℝ u) :
    HasLaw
      (fun ω ↦ (Matrix.of fun i j : Fin k ↦
        ⟪InnerProductSpace.gramSchmidtNormed ℝ (G ω) i, u j⟫_ℝ).det ^ 2)
      ((Measure.pi fun j : Fin k ↦ betaMeasure (((j : ℕ) + 1 : ℝ) / 2)
        (((Module.finrank ℝ E - k : ℕ) : ℝ) / 2)).map (fun b ↦ ∏ j, b j)) P := by
  refine (hG.hasLaw_sq_inner_ιMulti_gramSchmidtNormed hk_pos hk_lt hu).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [exteriorPower.inner_ιMulti_ιMulti, ← Matrix.det_transpose]; rfl

/-- Matrix-determinant (`Wilks' Lambda`) reduced `r = min k (p - k)` Beta-product law. -/
theorem HasLaw.hasLaw_sq_det_inner_gramSchmidtNormed_min {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P)
    (hk_pos : 1 ≤ k) (hk_lt : k < Module.finrank ℝ E) {u : Fin k → E} (hu : Orthonormal ℝ u) :
    HasLaw
      (fun ω ↦ (Matrix.of fun i j : Fin k ↦
        ⟪InnerProductSpace.gramSchmidtNormed ℝ (G ω) i, u j⟫_ℝ).det ^ 2)
      ((Measure.pi fun j : Fin (min k (Module.finrank ℝ E - k)) ↦
        betaMeasure (((j : ℕ) + 1 : ℝ) / 2)
          (((Module.finrank ℝ E - min k (Module.finrank ℝ E - k) : ℕ) : ℝ) / 2)).map
        (fun b ↦ ∏ j, b j)) P := by
  refine (hG.hasLaw_sq_inner_ιMulti_gramSchmidtNormed_min hk_pos hk_lt hu).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [exteriorPower.inner_ιMulti_ιMulti, ← Matrix.det_transpose]; rfl

end ProbabilitySpace
end SubspaceOverlapBetaLaw

section BoundaryAndWitness

/-- Full-dimension boundary sharpness (`k = Module.finrank ℝ E`): the squared subspace overlap
equals `1` almost surely and has atomic law `Measure.dirac 1`. -/
theorem HasLaw.hasLaw_sq_inner_ιMulti_gramSchmidtNormed_of_finrank_eq
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {G : Ω → Fin k → E}
    (hG : HasLaw G (Measure.pi fun _ : Fin k ↦ stdGaussian E) P)
    (hk_eq : k = Module.finrank ℝ E) {u : Fin k → E} (hu : Orthonormal ℝ u) :
    HasLaw
      (fun ω ↦ ⟪exteriorPower.ιMulti ℝ k (InnerProductSpace.gramSchmidtNormed ℝ (G ω)),
                exteriorPower.ιMulti ℝ k u⟫_ℝ ^ 2)
      (Measure.dirac 1) P := by
  have _ := hG.isProbabilityMeasure
  have hspan_top {v : Fin k → E} (hv : Orthonormal ℝ v) : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, hk_eq]
  refine hasLaw_dirac_of_ae_eq ?_
  filter_upwards [hG.ae_orthonormal_gramSchmidtNormed_pi_stdGaussian hk_eq.le] with ω hω
  rw [sq_inner_ιMulti_eq_of_orthonormal_same_span
      (InnerProductSpace.gramSchmidtNormed ℝ (G ω)) hu hω
      ((hspan_top hω).trans (hspan_top hu).symm),
    real_inner_self_eq_norm_sq, norm_ιMulti_sq_of_orthonormal hω, one_pow]

/-- Concrete three-dimensional Stiefel witness (`p = 3`, `k = 2`, reduced rank `r = min 2 1 = 1`):
on `EuclideanSpace ℝ (Fin 3)` with `u = (e₀, e₁)`, the squared overlap simultaneously has law
`Beta(1/2, 1/2) * Beta(1, 1/2)` and `betaMeasure (1 / 2) 1`, with expectation `1 / 3`. -/
theorem exists_stiefelBetaOverlap_euclideanThree_witness :
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin 3)), Orthonormal ℝ u ∧
      HasLaw
        (fun g : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦
          ⟪exteriorPower.ιMulti ℝ 2 (InnerProductSpace.gramSchmidtNormed ℝ g),
            exteriorPower.ιMulti ℝ 2 u⟫_ℝ ^ 2)
        ((Measure.pi fun j : Fin 2 ↦
          betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (1 / 2)).map (fun b ↦ ∏ j, b j))
        (Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 3))) ∧
      HasLaw
        (fun g : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦
          ⟪exteriorPower.ιMulti ℝ 2 (InnerProductSpace.gramSchmidtNormed ℝ g),
            exteriorPower.ιMulti ℝ 2 u⟫_ℝ ^ 2)
        (betaMeasure (1 / 2) 1)
        (Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 3))) ∧
      ∫ g, ⟪exteriorPower.ιMulti ℝ 2 (InnerProductSpace.gramSchmidtNormed ℝ g),
              exteriorPower.ιMulti ℝ 2 u⟫_ℝ ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 3))) = 1 / 3 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let u : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun j ↦ b (Fin.castLE (by decide) j)
  have hu : Orthonormal ℝ u := b.orthonormal.comp _ (Fin.castLE_injective (by decide))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hG : HasLaw (id : (Fin 2 → EuclideanSpace ℝ (Fin 3)) → Fin 2 → EuclideanSpace ℝ (Fin 3))
      (Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 3)))
      (Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 3))) := HasLaw.id
  have h1 : HasLaw
      (fun g : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦
        ⟪exteriorPower.ιMulti ℝ 2 (InnerProductSpace.gramSchmidtNormed ℝ g),
          exteriorPower.ιMulti ℝ 2 u⟫_ℝ ^ 2)
      ((Measure.pi fun j : Fin 2 ↦
        betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (1 / 2)).map (fun b ↦ ∏ j, b j))
      (Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 3))) := by
    simpa [hdim] using hG.hasLaw_sq_inner_ιMulti_gramSchmidtNormed (by decide) (by omega) hu
  refine ⟨u, hu, h1, ?_, ?_⟩
  · have hcomm : (Measure.pi fun j : Fin 2 ↦
          betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (1 / 2)).map (fun b ↦ ∏ j, b j) =
        (Measure.pi fun ℓ : Fin 1 ↦
          betaMeasure (((ℓ : ℕ) + 1 : ℝ) / 2) (((2 : ℕ) : ℝ) / 2)).map (fun b ↦ ∏ ℓ, b ℓ) := by
      simpa using map_prod_pi_betaMeasure_comm (k := 2) (r := 1) (by decide) (by decide)
    have h0 := map_prod_pi_betaMeasure_chain (a := 1 / 2) (d := 1)
      (by positivity) (by positivity) 0
    have hμ : (fun ℓ : Fin 1 ↦ betaMeasure (((ℓ : ℕ) + 1 : ℝ) / 2) (((2 : ℕ) : ℝ) / 2)) =
        fun ℓ : Fin 1 ↦ betaMeasure (1 / 2 + (ℓ : ℕ) * 1) 1 := by
      funext ℓ; rw [Fin.eq_zero ℓ]; norm_num
    have heq : (Measure.pi fun j : Fin 2 ↦
          betaMeasure (((j : ℕ) + 1 : ℝ) / 2) (1 / 2)).map (fun b ↦ ∏ j, b j) =
        betaMeasure (1 / 2) 1 := by rw [hcomm, hμ, h0]; norm_num
    rwa [← heq]
  · rw [integral_sq_inner_ιMulti_gramSchmidtNormed_pi_stdGaussian (by omega), hdim,
      norm_ιMulti_sq_of_orthonormal hu]
    norm_num

end BoundaryAndWitness
end ProbabilityTheory
