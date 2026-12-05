module

public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic

/-!
# Linear, Affine, and Product Invariance of Exponential Riesz Bases on $\mathbb{R}^d$

Invariance and product structure of exponential Riesz sequences, Hilbert frames, and countable
exponential Riesz bases on finite-measure subsets of $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):

1. **Monotonicity and symmetric Riesz/frame bounds (`InnerProductSpace`)**: relaxation of `(A, B)`
   bounds and equivalence with symmetric `(K⁻¹, K)`-bounds for `1 ≤ K`.
2. **Countable exponential Riesz bases (`MeasureTheory`)**: automatic injectivity and countability
   of exponential Riesz sequences, `IsExponentialRieszBasis`, `HasExponentialRieszBasis`, and
   invariance under a.e. congruence, translations, and nonzero scalar dilations.
3. **Invertible linear, matrix, and affine invariance (`MeasureTheory`)**: Jacobian scaling
   `volume (L '' Ω) = ENNReal.ofReal |det L| * volume Ω`, unitary pullback `lpLinearEquiv`, sharp
   `(|det L| * A, |det L| * B)` transformation via `LinearMap.adjoint`, and invariance of
   `HasExponentialRieszBasis` under linear equivalences, nonsingular matrices, and `≃ᵃ[ℝ]`.
4. **Euclidean product equivalence and tensor-product bases (`MeasureTheory`)**: coordinate
   concatenation equivalences `euclideanSpaceProdIsometry`, `euclideanSpaceProdEquiv`, and
   `euclideanSpaceProdMeasurableEquiv`, measure preservation, character multiplicativity, product
   volume identity, and `(A₁ * A₂, B₁ * B₂)` tensor-product exponential Riesz bases.
5. **Concrete witnesses (`MeasureTheory`)**: `centeredCube d`, `unitCubeIco d`, `∅`, a planar
   shear-translated square, `Set.univ` (`d ≥ 1`), and convergent frequency sets.

## Main declarations

* `InnerProductSpace.IsRieszSequence.mono_bounds`, `InnerProductSpace.IsHilbertFrame.mono_bounds`,
  `InnerProductSpace.IsRieszBasis.mono_bounds`,
  `InnerProductSpace.exists_isRieszSequence_iff_exists_ge_one`,
  `InnerProductSpace.exists_isHilbertFrame_iff_exists_ge_one`,
  `InnerProductSpace.exists_isRieszBasis_iff_exists_ge_one`
* `MeasureTheory.injective_of_isRieszSequence_expBasisLp`,
  `MeasureTheory.countable_of_isRieszSequence_expBasisLp`, `MeasureTheory.IsExponentialRieszBasis`,
  `MeasureTheory.isExponentialRieszBasis_iff_exists_ge_one`,
  `MeasureTheory.HasExponentialRieszBasis`, `MeasureTheory.hasExponentialRieszBasis_congr_ae_iff`,
  `MeasureTheory.hasExponentialRieszBasis_vadd_iff`,
  `MeasureTheory.hasExponentialRieszBasis_smul_iff`
* `MeasureTheory.expBasisFun_linearMap_right`, `MeasureTheory.volume_image_linearEquiv_eq`,
  `MeasureTheory.volume_image_linearEquiv_ne_top`, `MeasureTheory.lpLinearEquiv`,
  `MeasureTheory.lpLinearEquiv_expBasisLp`,
  `MeasureTheory.isRieszSequence_expBasisLp_linearEquiv_iff`,
  `MeasureTheory.isHilbertFrame_expBasisLp_linearEquiv_iff`,
  `MeasureTheory.isRieszBasis_expBasisLp_linearEquiv_iff`,
  `MeasureTheory.hasExponentialRieszBasis_linearEquiv_iff`,
  `MeasureTheory.hasExponentialRieszBasis_affine_iff`,
  `MeasureTheory.hasExponentialRieszBasis_affineEquiv_iff`,
  `MeasureTheory.volume_image_toEuclideanLin_eq`,
  `MeasureTheory.volume_image_toEuclideanLin_ne_top`,
  `MeasureTheory.isRieszBasis_expBasisLp_toEuclideanLin_iff`,
  `MeasureTheory.hasExponentialRieszBasis_toEuclideanLin_iff`,
  `MeasureTheory.hasExponentialRieszBasis_vadd_toEuclideanLin_iff`
* `MeasureTheory.euclideanSpaceProdIsometry`, `MeasureTheory.euclideanSpaceProdEquiv`,
  `MeasureTheory.euclideanSpaceProdMeasurableEquiv`,
  `MeasureTheory.measurePreserving_euclideanSpaceProdEquiv`,
  `MeasureTheory.expBasisFun_euclideanSpaceProdEquiv`,
  `MeasureTheory.volume_image_euclideanSpaceProdEquiv_prod`,
  `MeasureTheory.nullMeasurableSet_image_euclideanSpaceProdEquiv_prod`,
  `MeasureTheory.isRieszSequence_expBasisLp_euclideanSpaceProdEquiv_prod`,
  `MeasureTheory.isRieszBasis_expBasisLp_euclideanSpaceProdEquiv_prod`,
  `MeasureTheory.hasExponentialRieszBasis_image_euclideanSpaceProdEquiv_prod`
* `MeasureTheory.hasExponentialRieszBasis_centeredCube`, `MeasureTheory.shearMatrixFinTwo`,
  `MeasureTheory.hasExponentialRieszBasis_shear_centeredCube_finTwo`,
  `MeasureTheory.not_hasExponentialRieszBasis_univ`,
  `MeasureTheory.not_isExponentialRieszBasis_of_tendsto`
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace Pointwise ComplexConjugate Matrix

namespace InnerProductSpace
section MonoAndSymmetricBounds
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Relaxing `(A, B)`-Riesz sequence bounds to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsRieszSequence.mono_bounds {v : ι → H} {A B A' B' : ℝ} (hr : IsRieszSequence 𝕜 v A B)
    (hA' : 0 < A') (hAA : A' ≤ A) (hBB : B ≤ B') : IsRieszSequence 𝕜 v A' B' := by
  obtain ⟨_, hAB, hc⟩ := isRieszSequence_iff.mp hr
  refine isRieszSequence_iff.mpr ⟨hA', (hAA.trans hAB).trans hBB, fun c ↦ ?_⟩
  have hsum : 0 ≤ ∑ i ∈ c.support, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right hAA hsum).trans (hc c).1,
    (hc c).2.trans (mul_le_mul_of_nonneg_right hBB hsum)⟩

/-- Relaxing `(A, B)`-Hilbert frame bounds to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsHilbertFrame.mono_bounds {v : ι → H} {A B A' B' : ℝ} (hf : IsHilbertFrame 𝕜 v A B)
    (hA' : 0 < A') (hAA : A' ≤ A) (hBB : B ≤ B') : IsHilbertFrame 𝕜 v A' B' := by
  obtain ⟨_, hAB, hx⟩ := isHilbertFrame_iff.mp hf
  refine isHilbertFrame_iff.mpr ⟨hA', (hAA.trans hAB).trans hBB, fun x ↦ ?_⟩
  obtain ⟨hs, hlow, hupp⟩ := hx x
  exact ⟨hs, (mul_le_mul_of_nonneg_right hAA (sq_nonneg ‖x‖)).trans hlow,
    hupp.trans (mul_le_mul_of_nonneg_right hBB (sq_nonneg ‖x‖))⟩

/-- Relaxing `(A, B)`-Riesz basis bounds to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsRieszBasis.mono_bounds {v : ι → H} {A B A' B' : ℝ} (hb : IsRieszBasis 𝕜 v A B)
    (hA' : 0 < A') (hAA : A' ≤ A) (hBB : B ≤ B') : IsRieszBasis 𝕜 v A' B' :=
  isRieszBasis_iff.mpr ⟨(isRieszBasis_iff.mp hb).1.mono_bounds hA' hAA hBB,
    (isRieszBasis_iff.mp hb).2⟩

private lemma exists_symm_bound_ge_one {A B : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 1 ≤ K ∧ 0 < K⁻¹ ∧ K⁻¹ ≤ A ∧ B ≤ K :=
  ⟨max 1 (max A⁻¹ B), le_max_left _ _, inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)),
    inv_le_of_inv_le₀ hA ((le_max_left A⁻¹ B).trans (le_max_right 1 _)),
    (le_max_right A⁻¹ B).trans (le_max_right 1 _)⟩

/-- Existence of `(A, B)`-Riesz sequence bounds is equivalent to `(K⁻¹, K)`-bounds with `1 ≤ K`. -/
theorem exists_isRieszSequence_iff_exists_ge_one {v : ι → H} :
    (∃ A B : ℝ, IsRieszSequence 𝕜 v A B) ↔ ∃ K : ℝ, 1 ≤ K ∧ IsRieszSequence 𝕜 v K⁻¹ K := by
  refine ⟨fun ⟨A, B, hr⟩ ↦ ?_, fun ⟨K, _, hr⟩ ↦ ⟨K⁻¹, K, hr⟩⟩
  obtain ⟨K, hK1, hKpos, hKA, hBK⟩ := exists_symm_bound_ge_one (isRieszSequence_iff.mp hr).1
  exact ⟨K, hK1, hr.mono_bounds hKpos hKA hBK⟩

/-- Existence of `(A, B)`-Hilbert frame bounds is equivalent to `(K⁻¹, K)`-bounds with `1 ≤ K`. -/
theorem exists_isHilbertFrame_iff_exists_ge_one {v : ι → H} :
    (∃ A B : ℝ, IsHilbertFrame 𝕜 v A B) ↔ ∃ K : ℝ, 1 ≤ K ∧ IsHilbertFrame 𝕜 v K⁻¹ K := by
  refine ⟨fun ⟨A, B, hf⟩ ↦ ?_, fun ⟨K, _, hf⟩ ↦ ⟨K⁻¹, K, hf⟩⟩
  obtain ⟨K, hK1, hKpos, hKA, hBK⟩ := exists_symm_bound_ge_one (isHilbertFrame_iff.mp hf).1
  exact ⟨K, hK1, hf.mono_bounds hKpos hKA hBK⟩

/-- Existence of `(A, B)`-Riesz basis bounds is equivalent to `(K⁻¹, K)`-bounds with `1 ≤ K`. -/
theorem exists_isRieszBasis_iff_exists_ge_one {v : ι → H} :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ↔ ∃ K : ℝ, 1 ≤ K ∧ IsRieszBasis 𝕜 v K⁻¹ K := by
  refine ⟨fun ⟨A, B, hb⟩ ↦ ?_, fun ⟨K, _, hb⟩ ↦ ⟨K⁻¹, K, hb⟩⟩
  obtain ⟨K, hK1, hKpos, hKA, hBK⟩ :=
    exists_symm_bound_ge_one (isRieszSequence_iff.mp (isRieszBasis_iff.mp hb).1).1
  exact ⟨K, hK1, hb.mono_bounds hKpos hKA hBK⟩
end MonoAndSymmetricBounds
end InnerProductSpace

namespace MeasureTheory

/-! ### Countable exponential Riesz bases and geometric invariances -/

section ExponentialRieszBasisDefs
variable {d : ℕ}

/-- The frequency map `ξ : ι → ℝ^d` of any exponential Riesz sequence on `Ω` is injective. -/
theorem injective_of_isRieszSequence_expBasisLp {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {ξ : ι → EuclideanSpace ℝ (Fin d)} {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expBasisLp Ω hΩ (ξ i)) A B) :
    Function.Injective ξ := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_dist_of_isRieszSequence_expBasisLp hΩ hr
  intro i j hij; by_contra hne
  have hle := hsep i j hne; rw [hij, sub_self, norm_zero] at hle; linarith

/-- Every exponential Riesz sequence on a finite-measure set `Ω ⊆ ℝ^d` has countable index `ι`. -/
theorem countable_of_isRieszSequence_expBasisLp {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {ξ : ι → EuclideanSpace ℝ (Fin d)} {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expBasisLp Ω hΩ (ξ i)) A B) :
    Countable ι := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_dist_of_isRieszSequence_expBasisLp hΩ hr
  have hinj := injective_of_isRieszSequence_expBasisLp hΩ hr
  have : DiscreteTopology (Set.range ξ) := by
    rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨_, i, rfl⟩
    have heq : ({⟨ξ i, ⟨i, rfl⟩⟩} : Set (Set.range ξ)) = Metric.ball ⟨ξ i, ⟨i, rfl⟩⟩ δ := by
      ext ⟨_, j, rfl⟩
      refine ⟨fun h ↦ by rw [Set.mem_singleton_iff.mp h]; exact Metric.mem_ball_self hδ,
        fun hx ↦ ?_⟩
      by_contra hne
      exact not_lt_of_ge (hsep j i fun h ↦ hne (Subtype.ext (congrArg ξ h)))
        (by simpa [Subtype.dist_eq, dist_eq_norm] using hx)
    rw [heq]; exact Metric.isOpen_ball
  have : Countable (Set.range ξ) :=
    (TopologicalSpace.separableSpace_iff_countable (α := Set.range ξ)).mp inferInstance
  exact Function.Injective.countable (f := Set.rangeFactorization ξ) fun i j h ↦
    hinj (congrArg Subtype.val h)

/-- `Λ ⊆ ℝ^d` generates an exponential Riesz basis of `L²(Ω)` (`volume Ω ≠ ⊤`). -/
def IsExponentialRieszBasis (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : volume Ω ≠ ⊤)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Λ.Countable ∧ ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun ξ : Λ ↦ expBasisLp Ω hΩ ξ.1) A B

theorem isExponentialRieszBasis_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : volume Ω ≠ ⊤)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : IsExponentialRieszBasis Ω hΩ Λ = (Λ.Countable ∧
      ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun ξ : Λ ↦ expBasisLp Ω hΩ ξ.1) A B) := by rfl

theorem isExponentialRieszBasis_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {hΩ : volume Ω ≠ ⊤} {Λ : Set (EuclideanSpace ℝ (Fin d))} : IsExponentialRieszBasis Ω hΩ Λ ↔
      Λ.Countable ∧
      ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun ξ : Λ ↦ expBasisLp Ω hΩ ξ.1) A B := by rfl

/-- Symmetric `(K⁻¹, K)`-bound characterization of `IsExponentialRieszBasis`. -/
theorem isExponentialRieszBasis_iff_exists_ge_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {hΩ : volume Ω ≠ ⊤} {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialRieszBasis Ω hΩ Λ ↔ Λ.Countable ∧ ∃ K : ℝ, 1 ≤ K ∧
      InnerProductSpace.IsRieszBasis ℂ (fun ξ : Λ ↦ expBasisLp Ω hΩ ξ.1) K⁻¹ K := by
  rw [isExponentialRieszBasis_iff, InnerProductSpace.exists_isRieszBasis_iff_exists_ge_one]

/-- Automatic countability reduces `IsExponentialRieszBasis` to `∃ A B, IsRieszBasis ℂ ... A B`. -/
theorem isExponentialRieszBasis_iff_exists_isRieszBasis {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {hΩ : volume Ω ≠ ⊤} {Λ : Set (EuclideanSpace ℝ (Fin d))} : IsExponentialRieszBasis Ω hΩ Λ ↔
      ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun ξ : Λ ↦ expBasisLp Ω hΩ ξ.1) A B := by
  rw [isExponentialRieszBasis_iff]; refine ⟨And.right, fun ⟨A, B, hb⟩ ↦ ⟨?_, A, B, hb⟩⟩
  have : Countable Λ :=
    countable_of_isRieszSequence_expBasisLp hΩ (InnerProductSpace.isRieszBasis_iff.mp hb).1
  exact Set.to_countable Λ

/-- `Ω ⊆ ℝ^d` admits an exponential Riesz basis if `volume Ω ≠ ⊤` and `L²(Ω)` has a countable
exponential Riesz basis. -/
def HasExponentialRieszBasis (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (hΩ : volume Ω ≠ ⊤) (Λ : Set (EuclideanSpace ℝ (Fin d))), IsExponentialRieszBasis Ω hΩ Λ

theorem hasExponentialRieszBasis_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasExponentialRieszBasis Ω = ∃ (hΩ : volume Ω ≠ ⊤) (Λ : Set (EuclideanSpace ℝ (Fin d))),
      IsExponentialRieszBasis Ω hΩ Λ := by rfl

theorem hasExponentialRieszBasis_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    HasExponentialRieszBasis Ω ↔ ∃ (hΩ : volume Ω ≠ ⊤) (Λ : Set (EuclideanSpace ℝ (Fin d))),
      IsExponentialRieszBasis Ω hΩ Λ := by rfl

/-- Symmetric `(K⁻¹, K)`-bound characterization of `HasExponentialRieszBasis`. -/
theorem hasExponentialRieszBasis_iff_exists_ge_one {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    HasExponentialRieszBasis Ω ↔ ∃ (hΩ : volume Ω ≠ ⊤) (Λ : Set (EuclideanSpace ℝ (Fin d))),
      Λ.Countable ∧ ∃ K : ℝ, 1 ≤ K ∧
        InnerProductSpace.IsRieszBasis ℂ (fun ξ : Λ ↦ expBasisLp Ω hΩ ξ.1) K⁻¹ K := by
  simp_rw [hasExponentialRieszBasis_iff, isExponentialRieszBasis_iff_exists_ge_one]

/-- Null-set invariance of `IsExponentialRieszBasis`. -/
theorem isExponentialRieszBasis_congr_ae_iff {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ₁ : volume Ω₁ ≠ ⊤) (hΩ₂ : volume Ω₂ ≠ ⊤) (hae : Ω₁ =ᵐ[volume] Ω₂)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialRieszBasis Ω₁ hΩ₁ Λ ↔ IsExponentialRieszBasis Ω₂ hΩ₂ Λ := by
  simp only [isExponentialRieszBasis_iff]
  exact and_congr_right fun _ ↦ exists_congr fun A ↦ exists_congr fun B ↦
    isRieszBasis_expBasisLp_congr_ae_iff hΩ₁ hΩ₂ hae Subtype.val A B

/-- Null-set invariance of `HasExponentialRieszBasis`. -/
theorem hasExponentialRieszBasis_congr_ae_iff {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hae : Ω₁ =ᵐ[volume] Ω₂) : HasExponentialRieszBasis Ω₁ ↔ HasExponentialRieszBasis Ω₂ := by
  have hvol : volume Ω₁ = volume Ω₂ := measure_congr hae; simp only [hasExponentialRieszBasis_iff]
  exact ⟨fun ⟨h₁, Λ, hΛ⟩ ↦ ⟨hvol ▸ h₁, Λ,
      (isExponentialRieszBasis_congr_ae_iff h₁ (hvol ▸ h₁) hae Λ).mp hΛ⟩,
    fun ⟨h₂, Λ, hΛ⟩ ↦ ⟨hvol.symm ▸ h₂, Λ,
      (isExponentialRieszBasis_congr_ae_iff (hvol.symm ▸ h₂) h₂ hae Λ).mpr hΛ⟩⟩

/-- Translation invariance of `IsExponentialRieszBasis`. -/
theorem isExponentialRieszBasis_vadd_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤)
    (a : EuclideanSpace ℝ (Fin d)) (haΩ : volume (a +ᵥ Ω) ≠ ⊤)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialRieszBasis (a +ᵥ Ω) haΩ Λ ↔ IsExponentialRieszBasis Ω hΩ Λ := by
  simp only [isExponentialRieszBasis_iff]
  exact and_congr_right fun _ ↦ exists_congr fun A ↦ exists_congr fun B ↦
    isRieszBasis_expBasisLp_vadd_iff hΩ a Subtype.val A B

/-- Spatial translation preserves `HasExponentialRieszBasis`. -/
theorem hasExponentialRieszBasis_vadd_iff (a : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasExponentialRieszBasis (a +ᵥ Ω) ↔ HasExponentialRieszBasis Ω := by
  simp only [hasExponentialRieszBasis_iff]
  refine ⟨fun ⟨haΩ, Λ, hΛ⟩ ↦ ?_, fun ⟨hΩ, Λ, hΛ⟩ ↦ ?_⟩
  · have hΩ : volume Ω ≠ ⊤ := by rwa [measure_vadd] at haΩ
    exact ⟨hΩ, Λ, (isExponentialRieszBasis_vadd_iff hΩ a haΩ Λ).mp hΛ⟩
  · have haΩ : volume (a +ᵥ Ω) ≠ ⊤ := by rwa [measure_vadd]
    exact ⟨haΩ, Λ, (isExponentialRieszBasis_vadd_iff hΩ a haΩ Λ).mpr hΛ⟩
end ExponentialRieszBasisDefs

/-! ### Invertible linear, matrix, and affine invariance -/

section LinearAndAffineInvariance
variable {d : ℕ} {ι : Type*}

/-- Pulling `T : ℝ^d →ₗ[ℝ] ℝ^d` across `expBasisFun` moves `LinearMap.adjoint T` to frequency. -/
theorem expBasisFun_linearMap_right (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ x : EuclideanSpace ℝ (Fin d)) :
    expBasisFun ξ (T x) = expBasisFun (LinearMap.adjoint T ξ) x := by
  rw [expBasisFun_eq_exp, expBasisFun_eq_exp, LinearMap.adjoint_inner_left]

/-- Lebesgue volume of `L '' Ω` under `L : ℝ^d ≃ₗ[ℝ] ℝ^d` scales by `|det L|`. -/
@[simp] theorem volume_image_linearEquiv_eq
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    volume (L '' Ω) = ENNReal.ofReal |LinearMap.det L.toLinearMap| * volume Ω :=
  Measure.addHaar_image_linearMap volume L.toLinearMap Ω

/-- The image of a finite-measure set under `L : ℝ^d ≃ₗ[ℝ] ℝ^d` has finite volume. -/
theorem volume_image_linearEquiv_ne_top {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : volume (L '' Ω) ≠ ⊤ := by
  rw [volume_image_linearEquiv_eq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ

theorem volume_image_linearEquiv_ne_top_iff
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : volume (L '' Ω) ≠ ⊤ ↔ volume Ω ≠ ⊤ :=
  ⟨fun h ↦ by
    have h' := volume_image_linearEquiv_ne_top h L.symm
    have himg : L.symm '' (L '' Ω) = Ω := by ext x; simp
    rwa [himg] at h', fun h ↦ volume_image_linearEquiv_ne_top h L⟩

/-- Pushforward under `L : ℝ^d ≃ₗ[ℝ] ℝ^d` preserves Lebesgue measure rescaled by `|det L|`. -/
theorem measurePreserving_linearEquiv_smul_volume
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving L (ENNReal.ofReal |LinearMap.det L.toLinearMap| • volume) volume := by
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' L).ne_zero
  have hpos : 0 < |LinearMap.det L.toLinearMap| := abs_pos.mpr hdet
  have hmeas : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩; rw [Measure.map_smul _ hmeas.aemeasurable]
  change ENNReal.ofReal |LinearMap.det L.toLinearMap| • Measure.map L.toLinearMap volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, smul_smul, abs_inv,
    ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]

/-- Pushforward under `L : ℝ^d ≃ₗ[ℝ] ℝ^d` sends `|det L| • volume.restrict Ω` to
`volume.restrict (L '' Ω)`. -/
theorem measurePreserving_linearEquiv_restrict
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving L (ENNReal.ofReal |LinearMap.det L.toLinearMap| • volume.restrict Ω)
      (volume.restrict (L '' Ω)) := by
  have hres := (measurePreserving_linearEquiv_smul_volume L).restrict_image_emb
    L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding Ω
  rwa [Measure.restrict_smul] at hres

private def lpCompMeasurePreservingEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → α}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ) (hgf : g ∘ f = id) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ f hf) fun h ↦
    ⟨Lp.compMeasurePreserving g hg h, Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving g hg h) hf,
        hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving h hg)] with x hx1 hx2
      change (Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg h) : α → ℂ) x = h x
      rw [hx1]; simp only [Function.comp_apply] at hx2 ⊢
      rw [hx2, show g (f x) = x from congrFun hgf x]⟩

private lemma eLpNorm_smul_measure_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : ℝ}
    (ha : 0 < a) (f : α → ℂ) :
    eLpNorm f 2 (ENNReal.ofReal a • μ) = ENNReal.ofReal (√a) * eLpNorm f 2 μ := by
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr ha).ne' f 2 μ]; congr 1
  rw [show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by simp, ENNReal.ofReal_rpow_of_pos ha,
    Real.sqrt_eq_rpow]

private lemma memLp_smul_measure_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : ℝ}
    (ha : 0 < a) {f : α → ℂ} : MemLp f 2 (ENNReal.ofReal a • μ) ↔ MemLp f 2 μ := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.smul_measure ENNReal.ofReal_ne_top⟩
  rw [MemLp] at hf ⊢; rw [eLpNorm_smul_measure_two ha f] at hf; by_contra htop
  rw [not_lt_top_iff.mp htop,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr ha)).ne'] at hf
  exact lt_irrefl ⊤ hf

private def lpSmulMeasureEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) {a : ℝ}
    (ha : 0 < a) : Lp ℂ 2 (ENNReal.ofReal a • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  have hc0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hrt : 0 < √a := Real.sqrt_pos.mpr ha
  have hrtC : (√a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt.ne'
  let toFun : Lp ℂ 2 (ENNReal.ofReal a • μ) → Lp ℂ 2 μ :=
    fun f ↦ (√a : ℂ) • ((memLp_smul_measure_iff ha).mp (Lp.memLp f)).toLp f
  have hto_ae : ∀ f, (toFun f : α → ℂ) =ᵐ[μ] fun x ↦ (√a : ℂ) * f x := fun f ↦ by
    filter_upwards [Lp.coeFn_smul (√a : ℂ) (((memLp_smul_measure_iff ha).mp (Lp.memLp f)).toLp f),
      MemLp.coeFn_toLp ((memLp_smul_measure_iff ha).mp (Lp.memLp f))] with x h1 h2
    dsimp only [toFun]; rw [h1]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h2]
  refine LinearIsometryEquiv.ofSurjective
    { toFun := toFun
      map_add' := fun f₁ f₂ ↦ Lp.ext <| by
        have hadd := Lp.coeFn_add f₁ f₂; rw [Measure.ae_ennreal_smul_measure_eq hc0] at hadd
        filter_upwards [hto_ae (f₁ + f₂), Lp.coeFn_add (toFun f₁) (toFun f₂),
          hto_ae f₁, hto_ae f₂, hadd] with x hx hta h1 h2 ha'
        simp only [Pi.add_apply] at hta ha' ⊢; rw [hx, hta, h1, h2, ha', mul_add]
      map_smul' := fun r f ↦ Lp.ext <| by
        have hsm := Lp.coeFn_smul r f; rw [Measure.ae_ennreal_smul_measure_eq hc0] at hsm
        filter_upwards [hto_ae (r • f), Lp.coeFn_smul r (toFun f), hto_ae f, hsm]
          with x hx hts h1 hs
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hts hs ⊢
        rw [hx, hts, h1, hs]; ring
      norm_map' := fun f ↦ by
        change ‖(√a : ℂ) • ((memLp_smul_measure_iff ha).mp (Lp.memLp f)).toLp f‖ = ‖f‖
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hrt.le, Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (MemLp.coeFn_toLp ((memLp_smul_measure_iff ha).mp (Lp.memLp f))),
          eLpNorm_smul_measure_two ha f, ENNReal.toReal_mul, ENNReal.toReal_ofReal hrt.le] }
    fun g ↦ ?_
  let f₀ : Lp ℂ 2 (ENNReal.ofReal a • μ) :=
    ((√a : ℂ)⁻¹) • ((memLp_smul_measure_iff ha).mpr (Lp.memLp g)).toLp g
  refine ⟨f₀, Lp.ext ?_⟩
  have h1 := Lp.coeFn_smul ((√a : ℂ)⁻¹) (((memLp_smul_measure_iff ha).mpr (Lp.memLp g)).toLp g)
  have h2 := MemLp.coeFn_toLp ((memLp_smul_measure_iff ha).mpr (Lp.memLp g))
  rw [Measure.ae_ennreal_smul_measure_eq hc0] at h1 h2
  filter_upwards [hto_ae f₀, h1, h2] with x hx h1x h2x
  change toFun f₀ x = g x; rw [hx]; dsimp only [f₀]; rw [h1x]
  simp only [Pi.smul_apply, smul_eq_mul]; rw [h2x, ← mul_assoc, mul_inv_cancel₀ hrtC, one_mul]

private lemma measurePreserving_linearEquiv_symm_restrict
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving L.symm (volume.restrict (L '' Ω))
      (ENNReal.ofReal |LinearMap.det L.toLinearMap| • volume.restrict Ω) := by
  have hpos : 0 < |LinearMap.det L.toLinearMap| := abs_pos.mpr (LinearEquiv.isUnit_det' L).ne_zero
  have h0 := measurePreserving_linearEquiv_restrict L.symm (L '' Ω)
  have himg : L.symm '' (L '' Ω) = Ω := by ext x; simp
  rw [himg, LinearEquiv.det_coe_symm L, abs_inv] at h0; refine ⟨h0.measurable, ?_⟩
  have hmap := congrArg (ENNReal.ofReal |LinearMap.det L.toLinearMap| • ·) h0.map_eq
  rw [← Measure.map_smul _ h0.measurable.aemeasurable, smul_smul,
    ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul] at hmap
  exact hmap

/-- Unitary isomorphism `L²(L '' Ω) ≃ₗᵢ[ℂ] L²(Ω)` multiplying pullbacks by `√|det L|`. -/
def lpLinearEquiv (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Lp ℂ 2 (volume.restrict (L '' Ω)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  (lpCompMeasurePreservingEquiv (measurePreserving_linearEquiv_restrict L Ω)
      (measurePreserving_linearEquiv_symm_restrict L Ω) (funext L.symm_apply_apply)).trans
    (lpSmulMeasureEquiv (volume.restrict Ω) (abs_pos.mpr (LinearEquiv.isUnit_det' L).ne_zero))

/-- Almost-everywhere evaluation formula for `lpLinearEquiv L Ω`. -/
theorem coeFn_lpLinearEquiv (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : Lp ℂ 2 (volume.restrict (L '' Ω))) :
    (lpLinearEquiv L Ω f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ (√|LinearMap.det L.toLinearMap| : ℂ) * f (L x) := by
  set D := |LinearMap.det L.toLinearMap|
  have hpos : 0 < D := abs_pos.mpr (LinearEquiv.isUnit_det' L).ne_zero
  have hc0 : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  set g := Lp.compMeasurePreserving L (measurePreserving_linearEquiv_restrict L Ω) f
  have hg_ae : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] fun x ↦ f (L x) := by
    have h1 := Lp.coeFn_compMeasurePreserving f (measurePreserving_linearEquiv_restrict L Ω)
    rwa [Measure.ae_ennreal_smul_measure_eq hc0] at h1
  filter_upwards [Lp.coeFn_smul (√D : ℂ) (((memLp_smul_measure_iff hpos).mp (Lp.memLp g)).toLp g),
    MemLp.coeFn_toLp ((memLp_smul_measure_iff hpos).mp (Lp.memLp g)), hg_ae] with x h1 h2 h3
  change (((√D : ℂ) • ((memLp_smul_measure_iff hpos).mp (Lp.memLp g)).toLp g :
    Lp ℂ 2 (volume.restrict Ω)) : EuclideanSpace ℝ (Fin d) → ℂ) x = _
  rw [h1]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h2, h3]

/-- Action of `lpLinearEquiv L Ω` on `expBasisLp (L '' Ω) hLΩ ξ`. -/
@[simp] theorem lpLinearEquiv_expBasisLp {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (hLΩ : volume (L '' Ω) ≠ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) : lpLinearEquiv L Ω (expBasisLp (L '' Ω) hLΩ ξ) =
      (√|LinearMap.det L.toLinearMap| : ℂ) •
        expBasisLp Ω hΩ (LinearMap.adjoint L.toLinearMap ξ) := by
  set D := |LinearMap.det L.toLinearMap|
  have hc0 : ENNReal.ofReal D ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (LinearEquiv.isUnit_det' L).ne_zero)).ne'
  have hcomp_ae : (fun x ↦ (expBasisLp (L '' Ω) hLΩ ξ : EuclideanSpace ℝ (Fin d) → ℂ) (L x))
      =ᵐ[volume.restrict Ω] fun x ↦ expBasisFun ξ (L x) := by
    have h := (measurePreserving_linearEquiv_restrict L Ω).quasiMeasurePreserving.ae_eq_comp
      (coeFn_expBasisLp (L '' Ω) hLΩ ξ)
    rwa [Measure.ae_ennreal_smul_measure_eq hc0] at h
  refine Lp.ext ?_
  filter_upwards [coeFn_lpLinearEquiv L Ω (expBasisLp (L '' Ω) hLΩ ξ), hcomp_ae,
    Lp.coeFn_smul (√D : ℂ) (expBasisLp Ω hΩ (LinearMap.adjoint L.toLinearMap ξ)),
    coeFn_expBasisLp Ω hΩ (LinearMap.adjoint L.toLinearMap ξ)] with x hx1 hx2 hx3 hx4
  rw [hx1, hx3]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hx2, hx4]
  exact congrArg ((√D : ℂ) * ·) (expBasisFun_linearMap_right L.toLinearMap ξ x)

private lemma norm_sqrt_abs_det_sq (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖(√|LinearMap.det L.toLinearMap| : ℂ)‖ ^ 2 = |LinearMap.det L.toLinearMap| := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)]

private lemma ofReal_sqrt_abs_det_ne_zero
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (√|LinearMap.det L.toLinearMap| : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (abs_pos.mpr (LinearEquiv.isUnit_det' L).ne_zero)).ne'

/-- **Invertible linear invariance of exponential Riesz sequences**. -/
theorem isRieszSequence_expBasisLp_linearEquiv_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hLΩ : volume (L '' Ω) ≠ ⊤) (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expBasisLp (L '' Ω) hLΩ (ξ i))
        (|LinearMap.det L.toLinearMap| * A) (|LinearMap.det L.toLinearMap| * B) ↔
      InnerProductSpace.IsRieszSequence ℂ
        (fun i ↦ expBasisLp Ω hΩ (LinearMap.adjoint L.toLinearMap (ξ i))) A B := by
  rw [← InnerProductSpace.isRieszSequence_map_linearIsometryEquiv_iff (lpLinearEquiv L Ω)]
  simp_rw [lpLinearEquiv_expBasisLp hΩ L hLΩ]
  simpa only [norm_sqrt_abs_det_sq] using isRieszSequence_const_smul_iff
    (v := fun i ↦ expBasisLp Ω hΩ (LinearMap.adjoint L.toLinearMap (ξ i)))
    (ofReal_sqrt_abs_det_ne_zero L) A B

/-- **Invertible linear invariance of exponential Hilbert frames**. -/
theorem isHilbertFrame_expBasisLp_linearEquiv_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hLΩ : volume (L '' Ω) ≠ ⊤) (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ expBasisLp (L '' Ω) hLΩ (ξ i))
        (|LinearMap.det L.toLinearMap| * A) (|LinearMap.det L.toLinearMap| * B) ↔
      InnerProductSpace.IsHilbertFrame ℂ
        (fun i ↦ expBasisLp Ω hΩ (LinearMap.adjoint L.toLinearMap (ξ i))) A B := by
  rw [← InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff (lpLinearEquiv L Ω)]
  simp_rw [lpLinearEquiv_expBasisLp hΩ L hLΩ]
  simpa only [norm_sqrt_abs_det_sq] using isHilbertFrame_const_smul_iff
    (v := fun i ↦ expBasisLp Ω hΩ (LinearMap.adjoint L.toLinearMap (ξ i)))
    (ofReal_sqrt_abs_det_ne_zero L) A B

/-- **Invertible linear invariance of exponential Riesz bases**. -/
theorem isRieszBasis_expBasisLp_linearEquiv_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hLΩ : volume (L '' Ω) ≠ ⊤) (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszBasis ℂ (fun i ↦ expBasisLp (L '' Ω) hLΩ (ξ i))
        (|LinearMap.det L.toLinearMap| * A) (|LinearMap.det L.toLinearMap| * B) ↔
      InnerProductSpace.IsRieszBasis ℂ
        (fun i ↦ expBasisLp Ω hΩ (LinearMap.adjoint L.toLinearMap (ξ i))) A B := by
  rw [← InnerProductSpace.isRieszBasis_map_linearIsometryEquiv_iff (lpLinearEquiv L Ω)]
  simp_rw [lpLinearEquiv_expBasisLp hΩ L hLΩ]
  simpa only [norm_sqrt_abs_det_sq] using isRieszBasis_const_smul_iff
    (v := fun i ↦ expBasisLp Ω hΩ (LinearMap.adjoint L.toLinearMap (ξ i)))
    (ofReal_sqrt_abs_det_ne_zero L) A B

private lemma injective_adjoint_linearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Function.Injective (LinearMap.adjoint L.toLinearMap) := by
  refine Function.LeftInverse.injective (g := LinearMap.adjoint L.symm.toLinearMap) fun x ↦ ?_
  have hcomp : LinearMap.adjoint L.symm.toLinearMap ∘ₗ LinearMap.adjoint L.toLinearMap =
      LinearMap.id := by rw [← LinearMap.adjoint_comp, L.comp_symm, LinearMap.adjoint_id]
  exact DFunLike.congr_fun hcomp x

/-- Set-level linear equivalence invariance for `IsExponentialRieszBasis`. -/
theorem isExponentialRieszBasis_linearEquiv_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hLΩ : volume (L '' Ω) ≠ ⊤) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialRieszBasis (L '' Ω) hLΩ Λ ↔
      IsExponentialRieszBasis Ω hΩ (LinearMap.adjoint L.toLinearMap '' Λ) := by
  set D := |LinearMap.det L.toLinearMap|
  have hpos : 0 < D := abs_pos.mpr (LinearEquiv.isUnit_det' L).ne_zero
  let e : Λ ≃ (LinearMap.adjoint L.toLinearMap '' Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    Equiv.Set.image _ Λ (injective_adjoint_linearEquiv L)
  simp only [isExponentialRieszBasis_iff_exists_isRieszBasis]
  refine ⟨fun ⟨A', B', hb'⟩ ↦ ?_, fun ⟨A, B, hb⟩ ↦ ?_⟩
  · have hb_scaled : InnerProductSpace.IsRieszBasis ℂ
        (fun ξ : Λ ↦ expBasisLp (L '' Ω) hLΩ ξ.1) (D * (D⁻¹ * A')) (D * (D⁻¹ * B')) := by
      rwa [mul_inv_cancel_left₀ hpos.ne', mul_inv_cancel_left₀ hpos.ne']
    exact ⟨D⁻¹ * A', D⁻¹ * B', (InnerProductSpace.isRieszBasis_comp_equiv_iff e).mp
      ((isRieszBasis_expBasisLp_linearEquiv_iff hΩ L hLΩ Subtype.val _ _).mp hb_scaled)⟩
  · exact ⟨D * A, D * B, (isRieszBasis_expBasisLp_linearEquiv_iff hΩ L hLΩ Subtype.val A B).mpr
      ((InnerProductSpace.isRieszBasis_comp_equiv_iff e).mpr hb)⟩

/-- Invertible linear maps on `ℝ^d` preserve `HasExponentialRieszBasis`. -/
theorem hasExponentialRieszBasis_linearEquiv_iff
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasExponentialRieszBasis (L '' Ω) ↔ HasExponentialRieszBasis Ω := by
  have hdown : ∀ (T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (S : Set (EuclideanSpace ℝ (Fin d))),
      HasExponentialRieszBasis (T '' S) → HasExponentialRieszBasis S := fun T S ⟨hTS, Λ, hΛ⟩ ↦
    let hS := (volume_image_linearEquiv_ne_top_iff T S).mp hTS
    ⟨hS, LinearMap.adjoint T.toLinearMap '' Λ,
      (isExponentialRieszBasis_linearEquiv_iff hS T hTS Λ).mp hΛ⟩
  refine ⟨hdown L Ω, fun hΩ ↦ ?_⟩
  have hsymm : L.symm '' (L '' Ω) = Ω := by ext x; simp
  exact hdown L.symm (L '' Ω) (hsymm.symm ▸ hΩ)

/-- Nonzero scalar dilation preserves `HasExponentialRieszBasis`. -/
theorem hasExponentialRieszBasis_smul_iff {c : ℝ} (hc : c ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasExponentialRieszBasis (c • Ω) ↔ HasExponentialRieszBasis Ω := by
  let L := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) c hc
  have himg : L '' Ω = c • Ω := by ext y; simp [L, Set.mem_smul_set]
  rw [← himg, hasExponentialRieszBasis_linearEquiv_iff]

/-- **Affine invariance of `HasExponentialRieszBasis`**. -/
theorem hasExponentialRieszBasis_affine_iff (v : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasExponentialRieszBasis (v +ᵥ (L '' Ω)) ↔ HasExponentialRieszBasis Ω := by
  rw [hasExponentialRieszBasis_vadd_iff, hasExponentialRieszBasis_linearEquiv_iff]

/-- Every affine equivalence `Φ : ℝ^d ≃ᵃ[ℝ] ℝ^d` preserves `HasExponentialRieszBasis`. -/
theorem hasExponentialRieszBasis_affineEquiv_iff
    (Φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasExponentialRieszBasis (Φ '' Ω) ↔ HasExponentialRieszBasis Ω := by
  have hΦ : ∀ x, Φ x = Φ 0 + Φ.linear x := fun x ↦ by
    have h0 := Φ.map_vadd 0 x; simp only [vadd_eq_add, add_zero] at h0; rw [h0, add_comm]
  have himg : Φ '' Ω = Φ 0 +ᵥ (Φ.linear '' Ω) := by
    ext y; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨Φ.linear x, ⟨x, hx, rfl⟩, by rw [← hxy, hΦ x]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, hΦ x]⟩⟩
  rw [himg, hasExponentialRieszBasis_affine_iff]

/-- Lebesgue volume of `Matrix.toEuclideanLin M '' Ω` equals `|M.det| * volume Ω`. -/
theorem volume_image_toEuclideanLin_eq (M : Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    volume (Matrix.toEuclideanLin M '' Ω) = ENNReal.ofReal |M.det| * volume Ω := by
  rw [Measure.addHaar_image_linearMap volume (Matrix.toEuclideanLin M) Ω, LinearMap.det_toLpLin]

/-- Finite volume is preserved by `Matrix.toEuclideanLin M`. -/
theorem volume_image_toEuclideanLin_ne_top {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤)
    (M : Matrix (Fin d) (Fin d) ℝ) : volume (Matrix.toEuclideanLin M '' Ω) ≠ ⊤ := by
  rw [volume_image_toEuclideanLin_eq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ

private lemma adjoint_toEuclideanCLE_eq_transpose {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    LinearMap.adjoint (M.toEuclideanCLE hM).toLinearEquiv.toLinearMap =
      Matrix.toEuclideanLin Mᵀ := by
  have hlin : (M.toEuclideanCLE hM).toLinearEquiv.toLinearMap = Matrix.toEuclideanLin M := by
    ext x; simp
  rw [hlin, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma image_toEuclideanCLE_eq {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (M.toEuclideanCLE hM).toLinearEquiv '' Ω = Matrix.toEuclideanLin M '' Ω := by ext y; simp

/-- Nonsingular real matrix invariance of exponential Riesz sequences (`M.det ≠ 0`). -/
theorem isRieszSequence_expBasisLp_toEuclideanLin_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (hMΩ : volume (Matrix.toEuclideanLin M '' Ω) ≠ ⊤) (ξ : ι → EuclideanSpace ℝ (Fin d))
    (A B : ℝ) :
    InnerProductSpace.IsRieszSequence ℂ
        (fun i ↦ expBasisLp (Matrix.toEuclideanLin M '' Ω) hMΩ (ξ i))
        (|M.det| * A) (|M.det| * B) ↔
      InnerProductSpace.IsRieszSequence ℂ
        (fun i ↦ expBasisLp Ω hΩ (Matrix.toEuclideanLin Mᵀ (ξ i))) A B := by
  let L := (M.toEuclideanCLE hM).toLinearEquiv; have himg := image_toEuclideanCLE_eq hM Ω
  have hLΩ : volume (L '' Ω) ≠ ⊤ := himg.symm ▸ hMΩ
  have hdet : LinearMap.det L.toLinearMap = M.det := M.det_toEuclideanCLE hM
  rw [← isRieszSequence_expBasisLp_congr_ae_iff hLΩ hMΩ (by rw [himg]) ξ, ← hdet,
    isRieszSequence_expBasisLp_linearEquiv_iff hΩ L hLΩ, adjoint_toEuclideanCLE_eq_transpose hM]

/-- Nonsingular real matrix invariance of exponential Hilbert frames (`M.det ≠ 0`). -/
theorem isHilbertFrame_expBasisLp_toEuclideanLin_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (hMΩ : volume (Matrix.toEuclideanLin M '' Ω) ≠ ⊤) (ξ : ι → EuclideanSpace ℝ (Fin d))
    (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ
        (fun i ↦ expBasisLp (Matrix.toEuclideanLin M '' Ω) hMΩ (ξ i))
        (|M.det| * A) (|M.det| * B) ↔
      InnerProductSpace.IsHilbertFrame ℂ
        (fun i ↦ expBasisLp Ω hΩ (Matrix.toEuclideanLin Mᵀ (ξ i))) A B := by
  let L := (M.toEuclideanCLE hM).toLinearEquiv; have himg := image_toEuclideanCLE_eq hM Ω
  have hLΩ : volume (L '' Ω) ≠ ⊤ := himg.symm ▸ hMΩ
  have hdet : LinearMap.det L.toLinearMap = M.det := M.det_toEuclideanCLE hM
  rw [← isHilbertFrame_expBasisLp_congr_ae_iff hLΩ hMΩ (by rw [himg]) ξ, ← hdet,
    isHilbertFrame_expBasisLp_linearEquiv_iff hΩ L hLΩ, adjoint_toEuclideanCLE_eq_transpose hM]

/-- Nonsingular real matrix invariance of exponential Riesz bases (`M.det ≠ 0`). -/
theorem isRieszBasis_expBasisLp_toEuclideanLin_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (hMΩ : volume (Matrix.toEuclideanLin M '' Ω) ≠ ⊤) (ξ : ι → EuclideanSpace ℝ (Fin d))
    (A B : ℝ) :
    InnerProductSpace.IsRieszBasis ℂ
        (fun i ↦ expBasisLp (Matrix.toEuclideanLin M '' Ω) hMΩ (ξ i))
        (|M.det| * A) (|M.det| * B) ↔
      InnerProductSpace.IsRieszBasis ℂ
        (fun i ↦ expBasisLp Ω hΩ (Matrix.toEuclideanLin Mᵀ (ξ i))) A B := by
  let L := (M.toEuclideanCLE hM).toLinearEquiv; have himg := image_toEuclideanCLE_eq hM Ω
  have hLΩ : volume (L '' Ω) ≠ ⊤ := himg.symm ▸ hMΩ
  have hdet : LinearMap.det L.toLinearMap = M.det := M.det_toEuclideanCLE hM
  rw [← isRieszBasis_expBasisLp_congr_ae_iff hLΩ hMΩ (by rw [himg]) ξ, ← hdet,
    isRieszBasis_expBasisLp_linearEquiv_iff hΩ L hLΩ, adjoint_toEuclideanCLE_eq_transpose hM]

/-- Nonsingular real matrices preserve `HasExponentialRieszBasis`. -/
theorem hasExponentialRieszBasis_toEuclideanLin_iff {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasExponentialRieszBasis (Matrix.toEuclideanLin M '' Ω) ↔ HasExponentialRieszBasis Ω := by
  rw [← image_toEuclideanCLE_eq hM Ω, hasExponentialRieszBasis_linearEquiv_iff]

/-- Nonsingular matrix-affine images `v +ᵥ (Matrix.toEuclideanLin M '' Ω)` preserve
`HasExponentialRieszBasis`. -/
theorem hasExponentialRieszBasis_vadd_toEuclideanLin_iff (v : EuclideanSpace ℝ (Fin d))
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasExponentialRieszBasis (v +ᵥ (Matrix.toEuclideanLin M '' Ω)) ↔
      HasExponentialRieszBasis Ω := by
  rw [hasExponentialRieszBasis_vadd_iff, hasExponentialRieszBasis_toEuclideanLin_iff hM]
end LinearAndAffineInvariance

/-! ### Euclidean product equivalence and tensor-product exponential Riesz bases -/

section EuclideanProduct

/-- Canonical linear isometry `WithLp 2 (ℝ^d × ℝ^k) ≃ₗᵢ[ℝ] ℝ^{d + k}` via `Fin.append`. -/
def euclideanSpaceProdIsometry (d k : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d + k)) :=
  LinearEquiv.isometryOfInner
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.append (WithLp.ofLp p.fst) (WithLp.ofLp p.snd))
      invFun := fun v ↦ WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin d ↦ v (Fin.castAdd k i)),
        WithLp.toLp 2 (fun j : Fin k ↦ v (Fin.natAdd d j)))
      left_inv := fun p ↦ (WithLp.ext_iff 2).mpr <|
        Prod.ext (PiLp.ext fun _ ↦ by simp) (PiLp.ext fun _ ↦ by simp)
      right_inv := fun v ↦ PiLp.ext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
      map_add' := fun p q ↦ PiLp.ext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
      map_smul' := fun c p ↦ PiLp.ext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i }
    fun p q ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_add, WithLp.prod_inner_apply, PiLp.inner_apply,
        PiLp.inner_apply]; simp [Fin.append_left, Fin.append_right]

theorem euclideanSpaceProdIsometry_def (d k : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))) :
    euclideanSpaceProdIsometry d k p =
      WithLp.toLp 2 (Fin.append (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := by rfl

@[simp, grind =] theorem euclideanSpaceProdIsometry_apply (d k : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))) (i : Fin (d + k)) :
    euclideanSpaceProdIsometry d k p i = Fin.append (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) i := by
  rfl

@[simp, grind =] theorem euclideanSpaceProdIsometry_symm_fst (d k : ℕ)
    (v : EuclideanSpace ℝ (Fin (d + k))) (i : Fin d) :
    ((euclideanSpaceProdIsometry d k).symm v).fst i = v (Fin.castAdd k i) := by rfl

@[simp, grind =] theorem euclideanSpaceProdIsometry_symm_snd (d k : ℕ)
    (v : EuclideanSpace ℝ (Fin (d + k))) (j : Fin k) :
    ((euclideanSpaceProdIsometry d k).symm v).snd j = v (Fin.natAdd d j) := by rfl

/-- Canonical linear equivalence `(ℝ^d × ℝ^k) ≃ₗ[ℝ] ℝ^{d + k}` concatenating coordinates. -/
def euclideanSpaceProdEquiv (d k : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + k)) :=
  (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))).symm.trans
    (euclideanSpaceProdIsometry d k).toLinearEquiv

theorem euclideanSpaceProdEquiv_def (d k : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) :
    euclideanSpaceProdEquiv d k p = euclideanSpaceProdIsometry d k (WithLp.toLp 2 p) := by rfl

@[simp, grind =] theorem euclideanSpaceProdEquiv_apply (d k : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) (i : Fin (d + k)) :
    euclideanSpaceProdEquiv d k p i = Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2) i := by rfl

@[simp, grind =] theorem euclideanSpaceProdEquiv_symm_fst (d k : ℕ)
    (v : EuclideanSpace ℝ (Fin (d + k))) (i : Fin d) :
    ((euclideanSpaceProdEquiv d k).symm v).1 i = v (Fin.castAdd k i) := by rfl

@[simp, grind =] theorem euclideanSpaceProdEquiv_symm_snd (d k : ℕ)
    (v : EuclideanSpace ℝ (Fin (d + k))) (j : Fin k) :
    ((euclideanSpaceProdEquiv d k).symm v).2 j = v (Fin.natAdd d j) := by rfl

/-- `euclideanSpaceProdEquiv` splits the Euclidean inner product into factor inner products. -/
theorem inner_euclideanSpaceProdEquiv (d k : ℕ)
    (p q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) :
    ⟪euclideanSpaceProdEquiv d k p, euclideanSpaceProdEquiv d k q⟫_ℝ =
      ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := by
  rw [euclideanSpaceProdEquiv_def, euclideanSpaceProdEquiv_def,
    (euclideanSpaceProdIsometry d k).inner_map_map, WithLp.prod_inner_apply]

/-- Measurable equivalence `(ℝ^d × ℝ^k) ≃ᵐ ℝ^{d + k}` induced by `euclideanSpaceProdEquiv d k`. -/
def euclideanSpaceProdMeasurableEquiv (d k : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) ≃ᵐ EuclideanSpace ℝ (Fin (d + k)) :=
  (euclideanSpaceProdEquiv d k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem euclideanSpaceProdMeasurableEquiv_def (d k : ℕ) : euclideanSpaceProdMeasurableEquiv d k =
    (euclideanSpaceProdEquiv d k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv := by rfl

@[simp] theorem coe_euclideanSpaceProdMeasurableEquiv (d k : ℕ) :
    (euclideanSpaceProdMeasurableEquiv d k :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (d + k))) =
      euclideanSpaceProdEquiv d k := by rfl

@[simp] theorem coe_euclideanSpaceProdMeasurableEquiv_symm (d k : ℕ) :
    ((euclideanSpaceProdMeasurableEquiv d k).symm :
      EuclideanSpace ℝ (Fin (d + k)) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) =
      (euclideanSpaceProdEquiv d k).symm := by rfl

/-- `euclideanSpaceProdEquiv d k` preserves Lebesgue measure from `volume.prod volume`. -/
theorem measurePreserving_euclideanSpaceProdEquiv (d k : ℕ) :
    MeasurePreserving (euclideanSpaceProdEquiv d k) (volume.prod volume) volume :=
  (euclideanSpaceProdIsometry d k).measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k)))

theorem measurePreserving_euclideanSpaceProdMeasurableEquiv (d k : ℕ) :
    MeasurePreserving (euclideanSpaceProdMeasurableEquiv d k) (volume.prod volume) volume :=
  measurePreserving_euclideanSpaceProdEquiv d k

/-- Multiplicativity of `expBasisFun` across `euclideanSpaceProdEquiv`. -/
@[simp] theorem expBasisFun_euclideanSpaceProdEquiv (d k : ℕ)
    (ξ x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) :
    expBasisFun (euclideanSpaceProdEquiv d k ξ) (euclideanSpaceProdEquiv d k x) =
      expBasisFun ξ.1 x.1 * expBasisFun ξ.2 x.2 := by
  rw [expBasisFun_eq_exp, expBasisFun_eq_exp, expBasisFun_eq_exp, inner_euclideanSpaceProdEquiv,
    Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Lebesgue volume of `euclideanSpaceProdEquiv d k '' (S ×ˢ K)` equals `volume S * volume K`. -/
@[simp] theorem volume_image_euclideanSpaceProdEquiv_prod (d k : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (K : Set (EuclideanSpace ℝ (Fin k))) :
    volume (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) = volume S * volume K := by
  let e := euclideanSpaceProdMeasurableEquiv d k
  have h : volume (e '' (S ×ˢ K)) = (volume.prod volume) (S ×ˢ K) := by
    rw [← (measurePreserving_euclideanSpaceProdMeasurableEquiv d k).map_eq,
      e.measurableEmbedding.map_apply, Set.preimage_image_eq _ e.injective]
  exact h.trans (Measure.prod_prod S K)

/-- Finite volume of `euclideanSpaceProdEquiv d k '' (S ×ˢ K)` when both factors are finite. -/
theorem volume_image_euclideanSpaceProdEquiv_prod_ne_top {d k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin k))}
    (hS : volume S ≠ ⊤) (hK : volume K ≠ ⊤) :
    volume (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) ≠ ⊤ := by
  rw [volume_image_euclideanSpaceProdEquiv_prod]; exact ENNReal.mul_ne_top hS hK

/-- `euclideanSpaceProdEquiv d k` maps Borel-measurable rectangles to Borel-measurable sets. -/
theorem measurableSet_image_euclideanSpaceProdEquiv_prod {d k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin k))}
    (hS : MeasurableSet S) (hK : MeasurableSet K) :
    MeasurableSet (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) :=
  (euclideanSpaceProdMeasurableEquiv d k).measurableEmbedding.measurableSet_image.mpr (hS.prod hK)

/-- `euclideanSpaceProdEquiv d k` maps null-measurable rectangles to null-measurable sets. -/
theorem nullMeasurableSet_image_euclideanSpaceProdEquiv_prod {d k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin k))}
    (hS : NullMeasurableSet S volume) (hK : NullMeasurableSet K volume) :
    NullMeasurableSet (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) volume := by
  let e := euclideanSpaceProdMeasurableEquiv d k
  rw [show euclideanSpaceProdEquiv d k '' (S ×ˢ K) = e.symm ⁻¹' (S ×ˢ K) from
    e.toEquiv.image_eq_preimage_symm (S ×ˢ K)]
  exact (hS.prod hK).preimage
    (measurePreserving_euclideanSpaceProdMeasurableEquiv d k).symm.quasiMeasurePreserving

/-- Translating the first factor of `S ×ˢ K` by `v` translates its image by `(v, 0)`. -/
theorem image_euclideanSpaceProdEquiv_vadd_prod (d k : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) (K : Set (EuclideanSpace ℝ (Fin k))) :
    euclideanSpaceProdEquiv d k '' ((v +ᵥ S) ×ˢ K) =
      euclideanSpaceProdEquiv d k (v, 0) +ᵥ (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) := by
  ext z; simp only [Set.mem_image, Set.mem_prod, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨⟨x, y⟩, ⟨⟨x₀, hx₀, hxx⟩, hy⟩, hz⟩ ↦
      ⟨euclideanSpaceProdEquiv d k (x₀, y), ⟨(x₀, y), ⟨hx₀, hy⟩, rfl⟩, ?_⟩,
    fun ⟨_, ⟨⟨x₀, y⟩, ⟨hx₀, hy⟩, rfl⟩, hz⟩ ↦ ⟨(v + x₀, y), ⟨⟨x₀, hx₀, rfl⟩, hy⟩, ?_⟩⟩
  · rw [← map_add, Prod.mk_add_mk, zero_add, hxx, hz]
  · rw [← hz, ← map_add, Prod.mk_add_mk, zero_add]

private lemma norm_lp_sq_eq_integral_of_ae_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℂ 2 ν) {g : α → ℂ} (h : (u : α → ℂ) =ᵐ[ν] g) : ‖u‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂ν := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  refine (ContinuousLinearMap.integral_comp_comm (RCLike.reCLM (K := ℂ))
    (L2.integrable_inner u u)).symm.trans (integral_congr_ae ?_)
  filter_upwards [h] with z hz
  change RCLike.re ⟪(u : α → ℂ) z, (u : α → ℂ) z⟫_ℂ = ‖g z‖ ^ 2; rw [hz, inner_self_eq_norm_sq]

private lemma measurePreserving_euclideanSpaceProdEquiv_restrict (d k : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (K : Set (EuclideanSpace ℝ (Fin k))) :
    MeasurePreserving (euclideanSpaceProdEquiv d k) ((volume.restrict S).prod (volume.restrict K))
      (volume.restrict (euclideanSpaceProdEquiv d k '' (S ×ˢ K))) := by
  rw [Measure.prod_restrict]
  exact (measurePreserving_euclideanSpaceProdMeasurableEquiv d k).restrict_image_emb
    (euclideanSpaceProdMeasurableEquiv d k).measurableEmbedding (S ×ˢ K)

private def lpEuclideanProdEquiv {d k : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin k))) :
    Lp ℂ 2 (volume.restrict (euclideanSpaceProdEquiv d k '' (S ×ˢ K))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume.restrict S).prod (volume.restrict K)) := by
  let e := euclideanSpaceProdMeasurableEquiv d k
  have hf := measurePreserving_euclideanSpaceProdEquiv_restrict d k S K
  exact lpCompMeasurePreservingEquiv hf ⟨e.symm.measurable, by
    rw [← hf.map_eq, Measure.map_map e.symm.measurable hf.measurable,
      show e.symm ∘ euclideanSpaceProdEquiv d k = id from funext e.symm_apply_apply,
      Measure.map_id]⟩ (funext e.symm_apply_apply)

private lemma coeFn_lpEuclideanProdEquiv_expBasisLp {d k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin k))}
    (hSK : volume (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) ≠ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) (η : EuclideanSpace ℝ (Fin k)) :
    Filter.EventuallyEq (ae ((volume.restrict S).prod (volume.restrict K)))
      (lpEuclideanProdEquiv S K (expBasisLp (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) hSK
        (euclideanSpaceProdEquiv d k (ξ, η))) :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) → ℂ)
      (fun p ↦ expBasisFun ξ p.1 * expBasisFun η p.2) := by
  have hf := measurePreserving_euclideanSpaceProdEquiv_restrict d k S K
  let u := expBasisLp (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) hSK
    (euclideanSpaceProdEquiv d k (ξ, η))
  filter_upwards [Lp.coeFn_compMeasurePreserving u hf, hf.quasiMeasurePreserving.ae_eq_comp
    (coeFn_expBasisLp (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) hSK
      (euclideanSpaceProdEquiv d k (ξ, η)))] with p hp1 hp2
  change (Lp.compMeasurePreserving (euclideanSpaceProdEquiv d k) hf u : _ → ℂ) p = _
  rw [hp1]; simp only [Function.comp_apply] at hp2 ⊢; rw [hp2, expBasisFun_euclideanSpaceProdEquiv]

private lemma coeFn_finset_sum_lp {α : Type*} [MeasurableSpace α] {ν : Measure α} {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (v : ι → Lp ℂ 2 ν) {g : ι → α → ℂ}
    (hg : ∀ i ∈ s, (v i : α → ℂ) =ᵐ[ν] g i) :
    ((∑ i ∈ s, c i • v i : Lp ℂ 2 ν) : α → ℂ) =ᵐ[ν] fun z ↦ ∑ i ∈ s, c i * g i z := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards [Lp.coeFn_zero ℂ 2 ν] with z hz; simpa using hz
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • v a) (∑ i ∈ s, c i • v i), Lp.coeFn_smul (c a) (v a),
      hg a (Finset.mem_insert_self a s), ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]
      with z hadd hsm ha' hs'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm
    rw [hadd, hsm, ha', hs', Finset.sum_insert ha]

/-- **Tensor-product exponential Riesz sequences** on `S ×ˢ K`. -/
theorem isRieszSequence_expBasisLp_euclideanSpaceProdEquiv_prod {d k : ℕ} {ι₁ ι₂ : Type*}
    {S : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin k))}
    (hS : volume S ≠ ⊤) (hK : volume K ≠ ⊤)
    (hSK : volume (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) ≠ ⊤)
    {ξ : ι₁ → EuclideanSpace ℝ (Fin d)} {η : ι₂ → EuclideanSpace ℝ (Fin k)} {A₁ B₁ A₂ B₂ : ℝ}
    (hr₁ : InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expBasisLp S hS (ξ i)) A₁ B₁)
    (hr₂ : InnerProductSpace.IsRieszSequence ℂ (fun j ↦ expBasisLp K hK (η j)) A₂ B₂) :
    InnerProductSpace.IsRieszSequence ℂ (fun p : ι₁ × ι₂ ↦
      expBasisLp (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) hSK
        (euclideanSpaceProdEquiv d k (ξ p.1, η p.2))) (A₁ * A₂) (B₁ * B₂) := by
  classical
  obtain ⟨hA₁, hAB₁, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hr₁
  obtain ⟨hA₂, hAB₂, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hr₂
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hS⟩
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hK⟩
  rw [← InnerProductSpace.isRieszSequence_map_linearIsometryEquiv_iff (lpEuclideanProdEquiv S K)]
  refine InnerProductSpace.isRieszSequence_iff_finset.mpr
    ⟨mul_pos hA₁ hA₂, mul_le_mul hAB₁ hAB₂ hA₂.le (hA₁.le.trans hAB₁), fun s c ↦ ?_⟩
  let s₁ := s.image Prod.fst; let s₂ := s.image Prod.snd
  let c' : ι₁ → ι₂ → ℂ := fun i j ↦ if (i, j) ∈ s then c (i, j) else 0
  have hsub : s ⊆ s₁ ×ˢ s₂ := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  let dFun : ι₁ → EuclideanSpace ℝ (Fin k) → ℂ := fun i y ↦ ∑ j ∈ s₂, c' i j * expBasisFun (η j) y
  let H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) → ℂ :=
    fun p ↦ ∑ q ∈ s, c q * (expBasisFun (ξ q.1) p.1 * expBasisFun (η q.2) p.2)
  have hH_eq : ∀ p, H p = ∑ i ∈ s₁, dFun i p.2 * expBasisFun (ξ i) p.1 := fun p ↦ by
    have h1 : H p = ∑ q ∈ s₁ ×ˢ s₂,
        c' q.1 q.2 * (expBasisFun (ξ q.1) p.1 * expBasisFun (η q.2) p.2) :=
      (Finset.sum_congr rfl fun q hq ↦ by simp [c', hq]).trans
        (Finset.sum_subset hsub fun q _ hqn ↦ by simp [c', hqn])
    rw [h1, Finset.sum_product]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [dFun, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_sum_c : ∑ q ∈ s, ‖c q‖ ^ 2 = ∑ i ∈ s₁, ∑ j ∈ s₂, ‖c' i j‖ ^ 2 := by
    rw [← Finset.sum_product']; exact (Finset.sum_congr rfl fun q hq ↦ by simp [c', hq]).trans
      (Finset.sum_subset hsub fun q _ hqn ↦ by simp [c', hqn])
  have hH_int : Integrable (fun p ↦ ‖H p‖ ^ 2) ((volume.restrict S).prod (volume.restrict K)) := by
    refine Integrable.of_bound (by fun_prop) ((∑ q ∈ s, ‖c q‖) ^ 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le s _).trans_eq <| Finset.sum_congr rfl fun q _ ↦ by simp) 2
  have hd_int : ∀ i : ι₁, Integrable (fun y ↦ ‖dFun i y‖ ^ 2) (volume.restrict K) := fun i ↦ by
    refine Integrable.of_bound (by fun_prop) ((∑ j ∈ s₂, ‖c' i j‖) ^ 2) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le s₂ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by simp) 2
  have hlhs_norm : ‖∑ q ∈ s, c q • lpEuclideanProdEquiv S K
      (expBasisLp (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) hSK
        (euclideanSpaceProdEquiv d k (ξ q.1, η q.2)))‖ ^ 2 =
      ∫ y, (∫ x, ‖H (x, y)‖ ^ 2 ∂volume.restrict S) ∂volume.restrict K := by
    rw [norm_lp_sq_eq_integral_of_ae_eq _ (coeFn_finset_sum_lp s c _ fun q _ ↦
        coeFn_lpEuclideanProdEquiv_expBasisLp hSK (ξ q.1) (η q.2)), integral_prod_symm _ hH_int]
  have hslice_S : ∀ y, ∫ x, ‖H (x, y)‖ ^ 2 ∂volume.restrict S =
      ‖∑ i ∈ s₁, dFun i y • expBasisLp S hS (ξ i)‖ ^ 2 := fun y ↦
    ((norm_lp_sq_eq_integral_of_ae_eq _ (coeFn_finset_sum_lp s₁ (fun i ↦ dFun i y) _ fun i _ ↦
      coeFn_expBasisLp S hS (ξ i))).trans
      (integral_congr_ae (ae_of_all _ fun x ↦ by rw [hH_eq (x, y)]))).symm
  have hd_S : ∀ i, ∫ y, ‖dFun i y‖ ^ 2 ∂volume.restrict K =
      ‖∑ j ∈ s₂, c' i j • expBasisLp K hK (η j)‖ ^ 2 := fun i ↦
    (norm_lp_sq_eq_integral_of_ae_eq _
      (coeFn_finset_sum_lp s₂ (c' i) _ fun j _ ↦ coeFn_expBasisLp K hK (η j))).symm
  have hsum_d_int := integrable_finsetSum s₁ fun i _ ↦ hd_int i
  have hslice_int := hH_int.integral_prod_right
  rw [hlhs_norm, hnorm_sum_c]; refine ⟨?_, ?_⟩
  · calc A₁ * A₂ * ∑ i ∈ s₁, ∑ j ∈ s₂, ‖c' i j‖ ^ 2
        = A₁ * ∑ i ∈ s₁, A₂ * ∑ j ∈ s₂, ‖c' i j‖ ^ 2 := by rw [mul_assoc, Finset.mul_sum]
      _ ≤ A₁ * ∑ i ∈ s₁, ∫ y, ‖dFun i y‖ ^ 2 ∂volume.restrict K :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            rw [hd_S]; exact hr₂.le_norm_sum_sq s₂ (c' i)) hA₁.le
      _ = ∫ y, A₁ * ∑ i ∈ s₁, ‖dFun i y‖ ^ 2 ∂volume.restrict K := by
          rw [integral_const_mul, integral_finsetSum s₁ fun i _ ↦ hd_int i]
      _ ≤ ∫ y, (∫ x, ‖H (x, y)‖ ^ 2 ∂volume.restrict S) ∂volume.restrict K :=
          integral_mono (hsum_d_int.const_mul A₁) hslice_int fun y ↦ by
            rw [hslice_S]; exact hr₁.le_norm_sum_sq s₁ fun i ↦ dFun i y
  · calc ∫ y, (∫ x, ‖H (x, y)‖ ^ 2 ∂volume.restrict S) ∂volume.restrict K
        ≤ ∫ y, B₁ * ∑ i ∈ s₁, ‖dFun i y‖ ^ 2 ∂volume.restrict K :=
          integral_mono hslice_int (hsum_d_int.const_mul B₁) fun y ↦ by
            rw [hslice_S]; exact hr₁.norm_sum_sq_le s₁ fun i ↦ dFun i y
      _ = B₁ * ∑ i ∈ s₁, ∫ y, ‖dFun i y‖ ^ 2 ∂volume.restrict K := by
          rw [integral_const_mul, integral_finsetSum s₁ fun i _ ↦ hd_int i]
      _ ≤ B₁ * ∑ i ∈ s₁, B₂ * ∑ j ∈ s₂, ‖c' i j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            rw [hd_S]; exact hr₂.norm_sum_sq_le s₂ (c' i)) (hA₁.le.trans hAB₁)
      _ = B₁ * B₂ * ∑ i ∈ s₁, ∑ j ∈ s₂, ‖c' i j‖ ^ 2 := by rw [← Finset.mul_sum, ← mul_assoc]

private lemma lintegral_enorm_sq_lt_top {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f : Lp ℂ 2 ν) : ∫⁻ z, ‖(f : α → ℂ) z‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
  have heq := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  rw [NNReal.coe_ofNat, ENNReal.coe_ofNat] at heq; rw [← heq]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (Lp.eLpNorm_ne_top f)

private lemma memLp_two_of_lintegral_sq_lt_top {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℂ} (hg : AEStronglyMeasurable g ν) (hlt : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂ν < ⊤) :
    MemLp g 2 ν := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma memLp_slice_integral_two {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν]
    (f : Lp ℂ 2 (μ.prod ν)) {ψ : β → ℂ} (hψ_meas : Measurable ψ) (hψ_norm : ∀ y, ‖ψ y‖ = 1) :
    MemLp (fun x ↦ ∫ y, ψ y * f (x, y) ∂ν) 2 μ := by
  have hf_meas : AEStronglyMeasurable (f : α × β → ℂ) (μ.prod ν) := Lp.aestronglyMeasurable f
  have hprod_meas := (hψ_meas.comp measurable_snd).aestronglyMeasurable.mul hf_meas
  refine memLp_two_of_lintegral_sq_lt_top hprod_meas.integral_prod_right' ?_
  have hpoint : ∀ᵐ x ∂μ, ‖∫ y, ψ y * (f : α × β → ℂ) (x, y) ∂ν‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ y, ‖(f : α × β → ℂ) (x, y)‖ₑ ^ (2 : ℝ) ∂ν) * ν Set.univ := by
    filter_upwards [hf_meas.prodMk_left] with x hx_meas
    calc ‖∫ y, ψ y * (f : α × β → ℂ) (x, y) ∂ν‖ₑ ^ (2 : ℝ)
        ≤ (∫⁻ y, ‖(f : α × β → ℂ) (x, y)‖ₑ * 1 ∂ν) ^ (2 : ℝ) := by
          refine (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _)
            (by positivity)).trans_eq ?_
          congr 2; ext y
          have hψ1 : ‖ψ y‖ₑ = 1 := by rw [← ofReal_norm, hψ_norm y, ENNReal.ofReal_one]
          rw [eNorm_mul, hψ1, one_mul, mul_one]
      _ ≤ ((∫⁻ y, ‖(f : α × β → ℂ) (x, y)‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) *
            (∫⁻ _y, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
            hx_meas.eNorm aemeasurable_const) (by positivity)
      _ = (∫⁻ y, ‖(f : α × β → ℂ) (x, y)‖ₑ ^ (2 : ℝ) ∂ν) * ν Set.univ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one]
          simp
  calc ∫⁻ x, ‖∫ y, ψ y * (f : α × β → ℂ) (x, y) ∂ν‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ x, (∫⁻ y, ‖(f : α × β → ℂ) (x, y)‖ₑ ^ (2 : ℝ) ∂ν) * ν Set.univ ∂μ :=
        lintegral_mono_ae hpoint
    _ = (∫⁻ z, ‖(f : α × β → ℂ) z‖ₑ ^ (2 : ℝ) ∂μ.prod ν) * ν Set.univ := by
        rw [lintegral_mul_const'' _ (hf_meas.eNorm.pow_const (2 : ℝ)).lintegral_prod_right',
          lintegral_prod _ (hf_meas.eNorm.pow_const (2 : ℝ))]
    _ < ⊤ := ENNReal.mul_lt_top (lintegral_enorm_sq_lt_top f) (measure_lt_top ν Set.univ)

/-- **Tensor-product exponential Riesz bases** on `S ×ˢ K`. -/
theorem isRieszBasis_expBasisLp_euclideanSpaceProdEquiv_prod {d k : ℕ} {ι₁ ι₂ : Type*}
    {S : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin k))}
    (hS : volume S ≠ ⊤) (hK : volume K ≠ ⊤)
    (hSK : volume (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) ≠ ⊤)
    {ξ : ι₁ → EuclideanSpace ℝ (Fin d)} {η : ι₂ → EuclideanSpace ℝ (Fin k)} {A₁ B₁ A₂ B₂ : ℝ}
    (hb₁ : InnerProductSpace.IsRieszBasis ℂ (fun i ↦ expBasisLp S hS (ξ i)) A₁ B₁)
    (hb₂ : InnerProductSpace.IsRieszBasis ℂ (fun j ↦ expBasisLp K hK (η j)) A₂ B₂) :
    InnerProductSpace.IsRieszBasis ℂ (fun p : ι₁ × ι₂ ↦
      expBasisLp (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) hSK
        (euclideanSpaceProdEquiv d k (ξ p.1, η p.2))) (A₁ * A₂) (B₁ * B₂) := by
  obtain ⟨hr₁, _⟩ := InnerProductSpace.isRieszBasis_iff.mp hb₁
  obtain ⟨hr₂, _⟩ := InnerProductSpace.isRieszBasis_iff.mp hb₂
  have hf₁ := hb₁.isHilbertFrame; have hf₂ := hb₂.isHilbertFrame
  have : Countable ι₂ := countable_of_isRieszSequence_expBasisLp hK hr₂
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hS⟩
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hK⟩
  rw [← InnerProductSpace.isRieszBasis_map_linearIsometryEquiv_iff (lpEuclideanProdEquiv S K)]
  refine InnerProductSpace.isRieszBasis_iff.mpr
    ⟨(InnerProductSpace.isRieszSequence_map_linearIsometryEquiv_iff
      (lpEuclideanProdEquiv S K)).mpr
      (isRieszSequence_expBasisLp_euclideanSpaceProdEquiv_prod hS hK hSK hr₁ hr₂), ?_⟩
  set v : ι₁ × ι₂ → Lp ℂ 2 ((volume.restrict S).prod (volume.restrict K)) :=
    fun p ↦ lpEuclideanProdEquiv S K (expBasisLp (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) hSK
      (euclideanSpaceProdEquiv d k (ξ p.1, η p.2)))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]; intro f hf_orth
  have horth_ij : ∀ (i : ι₁) (j : ι₂), ⟪v (i, j), f⟫_ℂ = 0 := fun i j ↦
    hf_orth (v (i, j)) (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hf_meas : AEStronglyMeasurable (f : _ → ℂ) ((volume.restrict S).prod (volume.restrict K)) :=
    Lp.aestronglyMeasurable f
  have hf_int : Integrable f ((volume.restrict S).prod (volume.restrict K)) :=
    (Lp.memLp f).integrable one_le_two
  have hslice_zero : ∀ j : ι₂, ∀ᵐ x ∂volume.restrict S,
      ∫ y, expBasisFun (-η j) y * (f : _ → ℂ) (x, y) ∂volume.restrict K = 0 := fun j ↦ by
    have hG_mem := memLp_slice_integral_two f (measurable_expBasisFun (-η j))
      (fun y ↦ norm_expBasisFun (-η j) y)
    have hG_zero : hG_mem.toLp _ = 0 := hf₁.eq_zero_of_forall_inner_eq_zero fun i ↦ by
      have hprod_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
            expBasisFun (-ξ i) z.1 * (expBasisFun (-η j) z.2 * (f : _ → ℂ) z))
          ((volume.restrict S).prod (volume.restrict K)) :=
        hf_int.norm.mono'
          (((measurable_expBasisFun (-ξ i)).comp measurable_fst).aestronglyMeasurable.mul
            (((measurable_expBasisFun (-η j)).comp measurable_snd).aestronglyMeasurable.mul
              hf_meas)) (ae_of_all _ fun z ↦ by simp)
      calc ⟪expBasisLp S hS (ξ i), hG_mem.toLp _⟫_ℂ
          = ∫ x, (∫ y, expBasisFun (-ξ i) x *
              (expBasisFun (-η j) y * (f : _ → ℂ) (x, y)) ∂volume.restrict K)
              ∂volume.restrict S := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [coeFn_expBasisLp S hS (ξ i), MemLp.coeFn_toLp hG_mem] with x hx1 hx2
            rw [hx1, hx2, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_expBasisFun,
              ← integral_const_mul]
        _ = ⟪v (i, j), f⟫_ℂ := by
            rw [← integral_prod _ hprod_int, L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [coeFn_lpEuclideanProdEquiv_expBasisLp hSK (ξ i) (η j)] with z hz
            rw [hz, RCLike.inner_apply, ← Complex.star_def, star_mul', star_expBasisFun,
              star_expBasisFun]; ring
        _ = 0 := horth_ij i j
    filter_upwards [MemLp.coeFn_toLp hG_mem, hG_zero ▸ Lp.coeFn_zero ℂ 2 (volume.restrict S)]
      with x hx1 hx2
    exact hx1.symm.trans hx2
  have hf_prod_eq := lintegral_prod _ (hf_meas.eNorm.pow_const (2 : ℝ))
  have hf_lt : ∫⁻ x, ∫⁻ y, ‖(f : _ → ℂ) (x, y)‖ₑ ^ (2 : ℝ) ∂volume.restrict K ∂volume.restrict S <
      ⊤ := hf_prod_eq ▸ lintegral_enorm_sq_lt_top f
  have hae_lint_zero : ∀ᵐ x ∂volume.restrict S,
      ∫⁻ y, ‖(f : _ → ℂ) (x, y)‖ₑ ^ (2 : ℝ) ∂volume.restrict K = 0 := by
    filter_upwards [ae_all_iff.mpr hslice_zero,
      ae_lt_top' (hf_meas.eNorm.pow_const (2 : ℝ)).lintegral_prod_right' hf_lt.ne,
      hf_meas.prodMk_left] with x hx_orth hx_lt hx_meas
    have hfx_mem := memLp_two_of_lintegral_sq_lt_top hx_meas hx_lt
    have hfx_zero : hfx_mem.toLp _ = 0 := hf₂.eq_zero_of_forall_inner_eq_zero fun j ↦ by
      rw [L2.inner_def, ← hx_orth j]; refine integral_congr_ae ?_
      filter_upwards [coeFn_expBasisLp K hK (η j), MemLp.coeFn_toLp hfx_mem] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_expBasisFun]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [MemLp.coeFn_toLp hfx_mem, hfx_zero ▸ Lp.coeFn_zero ℂ 2 (volume.restrict K)]
      with y hy1 hy2
    simp [hy1.symm.trans hy2]
  have heLp : eLpNorm f 2 ((volume.restrict S).prod (volume.restrict K)) = 0 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf_meas,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, hf_prod_eq,
      (lintegral_congr_ae hae_lint_zero).trans lintegral_zero]; simp
  exact norm_eq_zero.mp (by rw [Lp.norm_def, heLp, ENNReal.toReal_zero])

/-- **Product closure of `HasExponentialRieszBasis`**. -/
theorem hasExponentialRieszBasis_image_euclideanSpaceProdEquiv_prod {d k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin k))}
    (hS : HasExponentialRieszBasis S) (hK : HasExponentialRieszBasis K) :
    HasExponentialRieszBasis (euclideanSpaceProdEquiv d k '' (S ×ˢ K)) := by
  obtain ⟨hS_vol, Λ₁, _, A₁, B₁, hb₁⟩ := hS; obtain ⟨hK_vol, Λ₂, _, A₂, B₂, hb₂⟩ := hK
  have hSK_vol := volume_image_euclideanSpaceProdEquiv_prod_ne_top hS_vol hK_vol
  let eΛ : (Λ₁ × Λ₂) ≃ (euclideanSpaceProdEquiv d k '' (Λ₁ ×ˢ Λ₂) :
      Set (EuclideanSpace ℝ (Fin (d + k)))) :=
    (Equiv.Set.prod Λ₁ Λ₂).symm.trans
      (Equiv.Set.image (euclideanSpaceProdEquiv d k) (Λ₁ ×ˢ Λ₂)
        (euclideanSpaceProdEquiv d k).injective)
  refine ⟨hSK_vol, euclideanSpaceProdEquiv d k '' (Λ₁ ×ˢ Λ₂),
    isExponentialRieszBasis_iff_exists_isRieszBasis.mpr ⟨A₁ * A₂, B₁ * B₂, ?_⟩⟩
  exact (InnerProductSpace.isRieszBasis_comp_equiv_iff eΛ).mp
    (isRieszBasis_expBasisLp_euclideanSpaceProdEquiv_prod hS_vol hK_vol hSK_vol hb₁ hb₂)
end EuclideanProduct

/-! ### Concrete positive and negative witnesses -/

section ConcreteWitnesses

/-- The empty frequency set `∅` generates a `(1, 1)`-exponential Riesz basis on `∅ ⊆ ℝ^d`. -/
theorem isExponentialRieszBasis_empty (d : ℕ) :
    IsExponentialRieszBasis (∅ : Set (EuclideanSpace ℝ (Fin d))) (by simp) ∅ := by
  refine ⟨Set.countable_empty, 1, 1, InnerProductSpace.isRieszBasis_iff.mpr ⟨?_, ?_⟩⟩
  · refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨zero_lt_one, le_rfl, fun s _ ↦ ?_⟩
    rw [Finset.eq_empty_of_isEmpty s]; simp
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]; intro f _
    rw [norm_eq_zero.mp (by simp [Lp.norm_def] : ‖f‖ = 0)]; exact Submodule.zero_mem _

/-- The empty subset `∅ ⊆ ℝ^d` admits an exponential Riesz basis. -/
theorem hasExponentialRieszBasis_empty (d : ℕ) :
    HasExponentialRieszBasis (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨by simp, ∅, isExponentialRieszBasis_empty d⟩

/-- `Set.range zLatticeVec` generates an exponential Riesz basis of `L²(centeredCube d)`. -/
theorem isExponentialRieszBasis_centeredCube (d : ℕ) :
    IsExponentialRieszBasis (centeredCube d) (by simp) (Set.range (zLatticeVec (d := d))) :=
  ⟨Set.countable_range _, 1, 1,
    (InnerProductSpace.isRieszBasis_comp_equiv_iff
      (Equiv.ofInjective _ (zLatticeVec_injective d))).mp (isRieszBasis_expBasisLp_centeredCube d)⟩

/-- For every `d : ℕ`, `centeredCube d` admits an exponential Riesz basis. -/
theorem hasExponentialRieszBasis_centeredCube (d : ℕ) :
    HasExponentialRieszBasis (centeredCube d) :=
  ⟨by simp, Set.range (zLatticeVec (d := d)), isExponentialRieszBasis_centeredCube d⟩

/-- For every `d : ℕ`, `unitCubeIco d` admits an exponential Riesz basis. -/
theorem hasExponentialRieszBasis_unitCubeIco (d : ℕ) :
    HasExponentialRieszBasis (unitCubeIco d) := by
  have h := hasExponentialRieszBasis_centeredCube d
  rwa [centeredCube_eq_vadd_unitCubeIco, hasExponentialRieszBasis_vadd_iff] at h

/-- Explicit non-orthogonal upper-triangular real shear matrix `[[1, 1], [0, 1]]` on `ℝ²`. -/
def shearMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0

theorem shearMatrixFinTwo_def : shearMatrixFinTwo =
    Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0) := by rfl

@[simp, grind =] theorem shearMatrixFinTwo_apply (i j : Fin 2) :
    shearMatrixFinTwo i j = if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0 := by rfl

@[simp] theorem det_shearMatrixFinTwo : shearMatrixFinTwo.det = 1 := by
  rw [Matrix.det_fin_two]; norm_num [shearMatrixFinTwo_apply]

/-- Concrete planar affine witness: `(1, -2) +ᵥ (shearMatrixFinTwo '' centeredCube 2)` admits an
exponential Riesz basis. -/
theorem hasExponentialRieszBasis_shear_centeredCube_finTwo :
    HasExponentialRieszBasis (WithLp.toLp 2 (![1, -2] : Fin 2 → ℝ) +ᵥ
      (Matrix.toEuclideanLin shearMatrixFinTwo '' centeredCube 2)) := by
  rw [hasExponentialRieszBasis_vadd_toEuclideanLin_iff _ (by simp)]
  exact hasExponentialRieszBasis_centeredCube 2

/-- For `d ≥ 1` (`[NeZero d]`), `Set.univ : Set (EuclideanSpace ℝ (Fin d))` has infinite volume. -/
theorem volume_univ_euclideanSpace_eq_top {d : ℕ} [NeZero d] :
    volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
  rw [eq_top_iff, ← ENNReal.iSup_natCast]; refine iSup_le fun n ↦ ?_
  let m : ℕ := max n 1
  calc (n : ℝ≥0∞) ≤ (m : ℝ≥0∞) := Nat.cast_le.mpr (le_max_left n 1)
    _ = (m : ℝ≥0∞) ^ 1 := (pow_one _).symm
    _ ≤ (m : ℝ≥0∞) ^ d := pow_right_mono₀ (by exact_mod_cast le_max_right n 1)
        (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
    _ = volume ((m : ℝ) • centeredCube d) := by
        rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, volume_centeredCube, mul_one,
          abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) d), ENNReal.ofReal_pow (Nat.cast_nonneg m),
          ENNReal.ofReal_natCast]
    _ ≤ volume Set.univ := measure_mono (Set.subset_univ _)

/-- For `d ≥ 1` (`[NeZero d]`), `Set.univ` does not admit an exponential Riesz basis. -/
theorem not_hasExponentialRieszBasis_univ {d : ℕ} [NeZero d] :
    ¬ HasExponentialRieszBasis (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro ⟨hvol, _⟩; exact hvol volume_univ_euclideanSpace_eq_top

/-- On `EuclideanSpace ℝ (Fin 2)`, `Set.univ` does not admit an exponential Riesz basis. -/
theorem not_hasExponentialRieszBasis_univ_finTwo :
    ¬ HasExponentialRieszBasis (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_hasExponentialRieszBasis_univ

/-- No frequency set `Λ ⊆ ℝ^d` containing an injective convergent sequence generates an
exponential Riesz basis on any finite-measure subset `Ω ⊆ ℝ^d`. -/
theorem not_isExponentialRieszBasis_of_tendsto {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℕ → EuclideanSpace ℝ (Fin d)} {ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective ξ) (hmem : ∀ n, ξ n ∈ Λ) (ht : Tendsto ξ atTop (𝓝 ξ₀)) :
    ¬ IsExponentialRieszBasis Ω hΩ Λ := by
  rintro ⟨_, A, B, hb⟩
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_dist_of_isRieszSequence_expBasisLp hΩ
    (InnerProductSpace.isRieszBasis_iff.mp hb).1
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq δ hδ
  have hclose := hN N le_rfl (N + 1) (Nat.le_succ N); rw [dist_eq_norm] at hclose
  have hne : (⟨ξ N, hmem N⟩ : Λ) ≠ ⟨ξ (N + 1), hmem (N + 1)⟩ := fun h ↦
    Nat.ne_of_lt (Nat.lt_succ_self N) (hinj (congrArg Subtype.val h))
  linarith [hsep ⟨ξ N, hmem N⟩ ⟨ξ (N + 1), hmem (N + 1)⟩ hne]

/-- On `centeredCube 2`, `{(n + 1)⁻¹ e₀ : n ∈ ℕ}` does not form an exponential Riesz basis. -/
theorem not_isExponentialRieszBasis_centeredCube_harmonic_finTwo :
    ¬ IsExponentialRieszBasis (centeredCube 2) (by simp)
        (Set.range fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have ht0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [one_div]
  have ht : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      atTop (𝓝 0) := by simpa using ht0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  refine not_isExponentialRieszBasis_of_tendsto (by simp) ?_ (fun n ↦ ⟨n, rfl⟩) ht
  intro m n hmn
  simpa [EuclideanSpace.single] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hmn
end ConcreteWitnesses
end MeasureTheory
