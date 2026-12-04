module

public import PaperLib.Geometry.RealAlgebraic.Dimension
public import PaperLib.Geometry.SemialgebraicFunction.Basic
public import PaperLib.RingTheory.Spectrum.Gelfand
public import PaperLib.Topology.Compactification.Basic

/-!
# Localization Presentation, Semialgebraic Stone--Čech Compactification, and Maximal Spectrum

This module develops the localization presentation
$\mathcal{S}(X) \cong \mathcal{S}^*(X)_{\mathcal{W}(X)}$, the semialgebraic Stone--Čech
compactification $\beta_s^* X := \mathrm{Max}(\mathcal{S}^*(X))$, and the correspondence between
maximal ideals of $\mathcal{S}(X)$ and $\mathcal{S}^*(X)$:

1. **Localization presentation (`Semialgebraic.nonVanishingBoundedSubmonoid`,
   `Semialgebraic.instIsLocalizationSemialgebraicSubalgebra`)**:
   - The multiplicative submonoid $\mathcal{W}(X) \subseteq \mathcal{S}^*(X)$ of nowhere-vanishing
     bounded continuous semialgebraic functions maps into units of $\mathcal{S}(X)$, and every
     $f \in \mathcal{S}(X)$ satisfies $f \cdot (1 + f^2)^{-1} = f / (1 + f^2) \in \mathcal{S}^*(X)$
     with $(1 + f^2)^{-1} \in \mathcal{W}(X)$, exhibiting $\mathcal{S}(X)$ as the localization
     $\mathcal{S}^*(X)_{\mathcal{W}(X)}$.
2. **Semialgebraic Stone--Čech compactification $\beta_s^* X := \mathrm{Max}(\mathcal{S}^*(X))$
   (`Semialgebraic.boundedFixedMaximalMap`, `Semialgebraic.boundedResidueEvalC`)**:
   - The canonical map $x \mapsto \mathfrak{m}_{\mathcal{S}^*(X), x}$ from $X$ to
     $\mathrm{Max}(\mathcal{S}^*(X))$ is continuous with dense range, and for finite $\sigma$ is a
     dense topological embedding into a compact Hausdorff space, hence a Hausdorff compactification
     (`TopologicalSpace.IsHausdorffCompactification`).
   - Every $f \in \mathcal{S}^*(X)$ induces a continuous real-valued extension
     `boundedResidueEvalC X hX f` on $\mathrm{Max}(\mathcal{S}^*(X))$, and
     $\mathrm{Max}(\mathcal{S}^*(X))$ satisfies the universal property of semialgebraic
     completeness and minimality among Hausdorff compactifications of $X$.
3. **Maximal ideals of $\mathcal{S}(X)$ versus $\mathcal{S}^*(X)$
   (`Semialgebraic.existsUnique_isMaximal_semialgebraic_comap_le`,
   `Semialgebraic.isFixedSemialgIdeal_semialgebraic_iff_comap_eq`,
   `Semialgebraic.isFixedSemialgIdeal_semialgebraic_iff_isFixedSemialgIdeal_bounded`)**:
   - Every maximal ideal $\mathfrak{m}^* \in \mathrm{Max}(\mathcal{S}^*(X))$ dominates the
     contraction $\mathfrak{m} \cap \mathcal{S}^*(X)$ of a unique maximal ideal
     $\mathfrak{m} \in \mathrm{Max}(\mathcal{S}(X))$.
   - For finite $\sigma$, $\mathfrak{m}$ is fixed iff $\mathfrak{m} \cap \mathcal{S}^*(X) =
     \mathfrak{m}^*$, and iff $\mathfrak{m}^*$ is fixed.
4. **Domain-authentic witnesses**:
   - Positive compactness/homeomorphism witness on $[0, 1] \subseteq \mathbb{R}$, negative
     free-maximal-ideal witness on $\mathbb{R}$ exhibiting a point in the compactification remainder
     with strictly smaller contraction $\mathfrak{m} \cap \mathcal{S}^*(\mathbb{R}) \subsetneq
     \mathfrak{m}^*$, and boundary dimension drop on $(0, 1) \subseteq \mathbb{R}$.

## Main declarations

- `Semialgebraic.nonVanishingBoundedSubmonoid`,
  `Semialgebraic.boundedToSemialgebraicAlgHom`,
  `Semialgebraic.instAlgebraBoundedSemialgebraic`,
  `Semialgebraic.instIsLocalizationSemialgebraicSubalgebra`.
- `Semialgebraic.boundedFixedMaximalMap`,
  `Semialgebraic.continuous_boundedFixedMaximalMap`,
  `Semialgebraic.denseRange_boundedFixedMaximalMap`,
  `Semialgebraic.injective_boundedFixedMaximalMap`,
  `Semialgebraic.isEmbedding_boundedFixedMaximalMap`,
  `Semialgebraic.isHausdorffCompactification_boundedFixedMaximalMap`,
  `Semialgebraic.continuous_boundedResidueEval`,
  `Semialgebraic.boundedResidueEvalC`,
  `Semialgebraic.boundedResidueEvalC_boundedFixedMaximalMap`,
  `Semialgebraic.existsUnique_continuous_comp_eq_boundedFixedMaximalMap`.
- `Semialgebraic.existsUnique_isMaximal_semialgebraic_comap_le`,
  `Semialgebraic.boundedToSemialgebraicMaximal`,
  `Semialgebraic.isFixedSemialgIdeal_semialgebraic_iff_comap_eq`,
  `Semialgebraic.isFixedSemialgIdeal_semialgebraic_iff_isFixedSemialgIdeal_bounded`.
- `Semialgebraic.unitIntervalFinOneHomeomorphBoundedMaximalSpectrum`,
  `Semialgebraic.isFixedSemialgIdeal_unitIntervalFinOne_correspondence`,
  `Semialgebraic.exists_free_maximal_bounded_and_semialgebraic_univ_finOne`,
  `Semialgebraic.semialgebraicDim_closure_sdiff_openUnitIntervalFinOne`.
-/

@[expose] public section

open Filter MvPolynomial Set TauCeti Topology

namespace Semialgebraic

/-! ### 1. Localization Presentation `𝒮(X) ≅ 𝒮*(X)_{𝒲(X)}` -/

section Localization

variable {σ : Type*}

/-- The multiplicative submonoid $\mathcal{W}(X) \subseteq \mathcal{S}^*(X)$ of nowhere-vanishing
bounded continuous semialgebraic functions on $X$. -/
def nonVanishingBoundedSubmonoid (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    Submonoid (boundedSemialgebraicSubalgebra X hX) where
  carrier := {f : boundedSemialgebraicSubalgebra X hX | ∀ x : ↥X, f.1 x ≠ 0}
  mul_mem' hf hg x := mul_ne_zero (hf x) (hg x)
  one_mem' _ := one_ne_zero

/-- Definitional unfolding of `Semialgebraic.nonVanishingBoundedSubmonoid`. -/
lemma nonVanishingBoundedSubmonoid_def (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    (nonVanishingBoundedSubmonoid X hX : Set (boundedSemialgebraicSubalgebra X hX)) =
      {f : boundedSemialgebraicSubalgebra X hX | ∀ x : ↥X, f.1 x ≠ 0} := rfl

/-- Membership characterization for `Semialgebraic.nonVanishingBoundedSubmonoid`. -/
@[simp, grind =]
theorem mem_nonVanishingBoundedSubmonoid_iff {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    {f : boundedSemialgebraicSubalgebra X hX} :
    f ∈ nonVanishingBoundedSubmonoid X hX ↔ ∀ x : ↥X, f.1 x ≠ 0 := Iff.rfl

/-- Canonical $\mathbb{R}$-algebra inclusion `boundedSemialgebraicSubalgebra X hX →ₐ[ℝ]
semialgebraicSubalgebra X hX`. -/
noncomputable def boundedToSemialgebraicAlgHom (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    boundedSemialgebraicSubalgebra X hX →ₐ[ℝ] semialgebraicSubalgebra X hX :=
  Subalgebra.inclusion (boundedSemialgebraicSubalgebra_le X hX)

/-- Definitional unfolding of `Semialgebraic.boundedToSemialgebraicAlgHom`. -/
lemma boundedToSemialgebraicAlgHom_def (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    boundedToSemialgebraicAlgHom X hX =
      Subalgebra.inclusion (boundedSemialgebraicSubalgebra_le X hX) := rfl

/-- Coercion of `boundedToSemialgebraicAlgHom X hX f` to `C(↥X, ℝ)`. -/
@[simp, grind =]
theorem coe_boundedToSemialgebraicAlgHom {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (f : boundedSemialgebraicSubalgebra X hX) :
    ((boundedToSemialgebraicAlgHom X hX f : semialgebraicSubalgebra X hX) : C(↥X, ℝ)) =
      (f : C(↥X, ℝ)) := rfl

/-- The canonical inclusion `boundedToSemialgebraicAlgHom X hX` is injective. -/
theorem injective_boundedToSemialgebraicAlgHom (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    Function.Injective (boundedToSemialgebraicAlgHom X hX) :=
  Subalgebra.inclusion_injective (boundedSemialgebraicSubalgebra_le X hX)

/-- Canonical `Algebra` structure on `semialgebraicSubalgebra X hX` over
`boundedSemialgebraicSubalgebra X hX` via `boundedToSemialgebraicAlgHom X hX`. -/
noncomputable instance instAlgebraBoundedSemialgebraic
    (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    Algebra (boundedSemialgebraicSubalgebra X hX) (semialgebraicSubalgebra X hX) :=
  RingHom.toAlgebra (boundedToSemialgebraicAlgHom X hX).toRingHom

/-- The structure map `algebraMap` from `boundedSemialgebraicSubalgebra X hX` to
`semialgebraicSubalgebra X hX` agrees with `(boundedToSemialgebraicAlgHom X hX).toRingHom`. -/
theorem algebraMap_boundedSemialgebraic_eq (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    algebraMap (boundedSemialgebraicSubalgebra X hX) (semialgebraicSubalgebra X hX) =
      (boundedToSemialgebraicAlgHom X hX).toRingHom := rfl

/-- Scalar tower `ℝ → 𝒮*(X) → 𝒮(X)`. -/
instance instIsScalarTowerBoundedSemialgebraic (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    IsScalarTower ℝ (boundedSemialgebraicSubalgebra X hX) (semialgebraicSubalgebra X hX) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- **Localization presentation (`[FG1, 3.2]`)**: `semialgebraicSubalgebra X hX` is the localization
of `boundedSemialgebraicSubalgebra X hX` at `nonVanishingBoundedSubmonoid X hX`. -/
noncomputable instance instIsLocalizationSemialgebraicSubalgebra
    (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    IsLocalization (nonVanishingBoundedSubmonoid X hX) (semialgebraicSubalgebra X hX) where
  map_units u := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨⟨fun x ↦ (u.1.1 x)⁻¹, u.1.1.continuous.inv₀ u.2⟩,
      inv_mem_semialgebraicSubalgebra u.1.2.1 u.2⟩, ?_⟩
    ext x
    exact mul_inv_cancel₀ (u.2 x)
  surj f := by
    let num : boundedSemialgebraicSubalgebra X hX :=
      ⟨⟨fun x ↦ f.1 x / (1 + f.1 x ^ 2),
        f.1.continuous.div (continuous_const.add (f.1.continuous.pow 2))
          fun x ↦ (by positivity : (0 : ℝ) < 1 + f.1 x ^ 2).ne'⟩,
        mul_inv_one_add_sq_mem_boundedSemialgebraicSubalgebra f.2⟩
    let den : nonVanishingBoundedSubmonoid X hX :=
      ⟨⟨⟨fun x ↦ (1 + f.1 x ^ 2)⁻¹,
        (continuous_const.add (f.1.continuous.pow 2)).inv₀
          fun x ↦ (by positivity : (0 : ℝ) < 1 + f.1 x ^ 2).ne'⟩,
        inv_one_add_sq_mem_boundedSemialgebraicSubalgebra f.2⟩,
        fun x ↦ (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + f.1 x ^ 2)).ne'⟩
    refine ⟨(num, den), Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
    change f.1 x * (1 + f.1 x ^ 2)⁻¹ = f.1 x / (1 + f.1 x ^ 2)
    rw [div_eq_mul_inv]
  exists_of_eq h := ⟨1, by simpa using injective_boundedToSemialgebraicAlgHom X hX h⟩

end Localization

/-! ### 2. Semialgebraic Stone--Čech Compactification `β_s^* X := Max(𝒮*(X))` -/

section StoneCechCompactification

variable {σ : Type*}

private theorem boundedResidueEval_nonneg_of_forall_nonneg {X : Set (σ → ℝ)}
    {hX : IsSemialgebraic X} (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))
    {f : boundedSemialgebraicSubalgebra X hX} (hf : ∀ x : ↥X, 0 ≤ f.1 x) :
    0 ≤ boundedResidueEval m f := by
  let s : boundedSemialgebraicSubalgebra X hX :=
    ⟨⟨fun x ↦ Real.sqrt (f.1 x), f.1.continuous.sqrt⟩,
      IsIntermediateSemialgebraicAlgebra.sqrt_mem f.2 hf⟩
  have hsq : f = s * s := Subtype.ext (ContinuousMap.ext fun x ↦ (Real.mul_self_sqrt (hf x)).symm)
  rw [hsq, map_mul]
  exact mul_self_nonneg _

private theorem boundedResidueEval_abs {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))
    (f : boundedSemialgebraicSubalgebra X hX) :
    boundedResidueEval m |f| = |boundedResidueEval m f| := by
  have hnonneg : 0 ≤ boundedResidueEval m |f| :=
    boundedResidueEval_nonneg_of_forall_nonneg m fun x ↦ abs_nonneg (f.1 x)
  have hsq_eq : boundedResidueEval m |f| ^ 2 = |boundedResidueEval m f| ^ 2 := by
    have habs_sq : |f| ^ 2 = f ^ 2 := Subtype.ext (ContinuousMap.ext fun x ↦ sq_abs (f.1 x))
    rw [← map_pow, habs_sq, map_pow, sq_abs]
  nlinarith [sq_nonneg (boundedResidueEval m |f| - |boundedResidueEval m f|),
    abs_nonneg (boundedResidueEval m f)]

private theorem boundedResidueEval_sup {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))
    (f g : boundedSemialgebraicSubalgebra X hX) :
    boundedResidueEval m (f ⊔ g) = max (boundedResidueEval m f) (boundedResidueEval m g) := by
  have hsplit : (2 : ℝ) • (f ⊔ g) = f + g + |f - g| := Subtype.ext (ContinuousMap.ext fun x ↦ by
    change 2 * max (f.1 x) (g.1 x) = f.1 x + g.1 x + |f.1 x - g.1 x|
    rcases le_total (f.1 x) (g.1 x) with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.2 hle)]; ring
    · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.2 hle)]; ring)
  have hmap := congrArg (boundedResidueEval m) hsplit
  rw [map_smul, smul_eq_mul, map_add, map_add, boundedResidueEval_abs, map_sub] at hmap
  rcases le_total (boundedResidueEval m f) (boundedResidueEval m g) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.2 hle)] at hmap; rw [max_eq_right hle]; linarith
  · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hmap; rw [max_eq_left hle]; linarith

/-- Canonical evaluation map `↥X → MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)` sending
`x` to the fixed maximal ideal `{f ∈ 𝒮*(X) | f(x) = 0}`. -/
noncomputable def boundedFixedMaximalMap (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    ↥X → MaximalSpectrum (boundedSemialgebraicSubalgebra X hX) :=
  fun x ↦ ⟨fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x,
    isMaximal_fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x⟩

/-- Definitional unfolding of `Semialgebraic.boundedFixedMaximalMap`. -/
lemma boundedFixedMaximalMap_def (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) (x : ↥X) :
    boundedFixedMaximalMap X hX x =
      ⟨fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x,
        isMaximal_fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x⟩ := rfl

/-- The underlying ideal of `boundedFixedMaximalMap X hX x` is `fixedMaximalIdeal _ x`. -/
@[simp, grind =]
theorem boundedFixedMaximalMap_asIdeal (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) (x : ↥X) :
    (boundedFixedMaximalMap X hX x).asIdeal =
      fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x := rfl

/-- Evaluating `boundedResidueEval` at `boundedFixedMaximalMap X hX x` recovers `f.1 x`. -/
@[simp, grind =]
theorem boundedResidueEval_boundedFixedMaximalMap (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (f : boundedSemialgebraicSubalgebra X hX) (x : ↥X) :
    boundedResidueEval (boundedFixedMaximalMap X hX x) f = f.1 x := by
  have hmem : f - algebraMap ℝ (boundedSemialgebraicSubalgebra X hX) (f.1 x) ∈
      (boundedFixedMaximalMap X hX x).asIdeal := by
    rw [boundedFixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff]
    change f.1 x - f.1 x = 0
    ring
  rw [mem_asIdeal_iff_boundedResidueEval_eq_zero, map_sub, boundedResidueEval_algebraMap,
    sub_eq_zero] at hmem
  exact hmem

/-- The canonical evaluation map `boundedFixedMaximalMap X hX` is continuous. -/
theorem continuous_boundedFixedMaximalMap (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    Continuous (boundedFixedMaximalMap X hX) := by
  rw [MaximalSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨f, rfl⟩
  have hpre : boundedFixedMaximalMap X hX ⁻¹'
      (MaximalSpectrum.basicOpen f : Set (MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))) =
      {x : ↥X | f.1 x ≠ 0} := by
    ext x
    simp [MaximalSpectrum.mem_basicOpen, mem_fixedMaximalIdeal_iff]
  rw [hpre]
  exact isOpen_ne.preimage f.1.continuous

/-- The image of `boundedFixedMaximalMap X hX` is dense in
`MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)`. -/
theorem denseRange_boundedFixedMaximalMap (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    DenseRange (boundedFixedMaximalMap X hX) := by
  refine dense_iff_inter_open.mpr fun U hU ⟨m, hmU⟩ ↦ ?_
  obtain ⟨_, ⟨f, rfl⟩, hmf, hsub⟩ :=
    MaximalSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU m hmU
  have hf_ne : f ≠ 0 := fun h0 ↦ hmf (h0 ▸ m.asIdeal.zero_mem)
  have hne_pt : ∃ x : ↥X, f.1 x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf_ne (Subtype.ext (ContinuousMap.ext hall))
  obtain ⟨x, hx⟩ := hne_pt
  refine ⟨boundedFixedMaximalMap X hX x, hsub ?_, ⟨x, rfl⟩⟩
  simp [MaximalSpectrum.mem_basicOpen, mem_fixedMaximalIdeal_iff, hx]

/-- When `σ` is finite, `boundedFixedMaximalMap X hX` is injective. -/
theorem injective_boundedFixedMaximalMap [Finite σ] (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    Function.Injective (boundedFixedMaximalMap X hX) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  intro x₁ x₂ heq
  obtain ⟨f, hf, _, hzero⟩ := distSq_div_one_add_mem_boundedSemialgebraicSubalgebra hX x₁.1
  have hmem₁ : (⟨f, hf⟩ : boundedSemialgebraicSubalgebra X hX) ∈
      (boundedFixedMaximalMap X hX x₁).asIdeal := by
    rw [boundedFixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff]
    exact (hzero x₁).mpr rfl
  have hmem₂ : (⟨f, hf⟩ : boundedSemialgebraicSubalgebra X hX) ∈
      (boundedFixedMaximalMap X hX x₂).asIdeal := heq ▸ hmem₁
  rw [boundedFixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff] at hmem₂
  exact Subtype.ext ((hzero x₂).mp hmem₂).symm

/-- When `σ` is finite, `boundedFixedMaximalMap X hX` is a topological embedding. -/
theorem isEmbedding_boundedFixedMaximalMap [Finite σ] (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    Topology.IsEmbedding (boundedFixedMaximalMap X hX) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  refine ⟨⟨(continuous_boundedFixedMaximalMap X hX).le_induced.antisymm fun U hU ↦ ?_⟩,
    injective_boundedFixedMaximalMap X hX⟩
  rw [isOpen_induced_iff]
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  have hex : ∀ x₀ : ↥X, x₀ ∈ (Subtype.val : ↥X → σ → ℝ) ⁻¹' W →
      ∃ h : boundedSemialgebraicSubalgebra X hX,
        boundedFixedMaximalMap X hX x₀ ∈ MaximalSpectrum.basicOpen h ∧
        boundedFixedMaximalMap X hX ⁻¹' (MaximalSpectrum.basicOpen h :
            Set (MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))) ⊆
          (Subtype.val : ↥X → σ → ℝ) ⁻¹' W := by
    intro x₀ hx₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW x₀.1 hx₀
    obtain ⟨g, hg, hgval, _⟩ := distSq_div_one_add_mem_boundedSemialgebraicSubalgebra hX x₀.1
    let δ : ℝ := ε ^ 2 / (1 + ε ^ 2)
    have hδ : 0 < δ := by positivity
    let h : boundedSemialgebraicSubalgebra X hX :=
      (algebraMap ℝ (boundedSemialgebraicSubalgebra X hX) δ - ⟨g, hg⟩) ⊔ 0
    refine ⟨h, ?_, fun z hz ↦ ?_⟩
    · rw [MaximalSpectrum.mem_basicOpen, boundedFixedMaximalMap_asIdeal,
        mem_fixedMaximalIdeal_iff]
      have hg0 : g x₀ = 0 := by rw [hgval]; simp
      change max (δ - g x₀) 0 ≠ 0
      rw [hg0, sub_zero, max_eq_left hδ.le]
      exact hδ.ne'
    · rw [Set.mem_preimage, SetLike.mem_coe, MaximalSpectrum.mem_basicOpen,
        boundedFixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff] at hz
      change max (δ - g z) 0 ≠ 0 at hz
      have hgz_lt : g z < δ := by
        by_contra hge
        push Not at hge
        exact hz (max_eq_right (sub_nonpos.mpr hge))
      rw [hgval] at hgz_lt
      let s : ℝ := ‖WithLp.toLp 2 (z.1 - x₀.1)‖ ^ 2
      have hs_nn : 0 ≤ s := sq_nonneg _
      have hs_lt : s < ε ^ 2 := by
        have hmul : s * (1 + ε ^ 2) < ε ^ 2 * (1 + s) := by
          have h1 := (div_lt_div_iff₀ (by positivity : 0 < 1 + s)
            (by positivity : 0 < 1 + ε ^ 2)).mp hgz_lt
          linarith
        nlinarith
      refine hball ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      have hcoord_sq : (z.1 i - x₀.1 i) ^ 2 ≤ s := by
        dsimp only [s]
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply]
        exact Finset.single_le_sum (f := fun j : σ ↦ (z.1 j - x₀.1 j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg _) hε.le, sq_abs]
      exact hcoord_sq.trans_lt hs_lt
  choose h hh₀ hhsub using hex
  refine ⟨⋃ (x₀ : ↥X) (hx₀ : x₀ ∈ (Subtype.val : ↥X → σ → ℝ) ⁻¹' W),
      (MaximalSpectrum.basicOpen (h x₀ hx₀) :
        Set (MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))),
    isOpen_iUnion fun x₀ ↦ isOpen_iUnion fun hx₀ ↦
      (MaximalSpectrum.basicOpen (h x₀ hx₀)).isOpen, ?_⟩
  ext z
  simp only [Set.mem_preimage, Set.mem_iUnion]
  exact ⟨fun ⟨x₀, hx₀, hz⟩ ↦ hhsub x₀ hx₀ hz, fun hz ↦ ⟨z, hz, hh₀ z hz⟩⟩

/-- **Semialgebraic Stone--Čech compactification (`[FG4, §4]`)**: when `σ` is finite,
`boundedFixedMaximalMap X hX : ↥X → MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)` is a
Hausdorff compactification of `↥X`. -/
theorem isHausdorffCompactification_boundedFixedMaximalMap [Finite σ]
    (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    TopologicalSpace.IsHausdorffCompactification (boundedFixedMaximalMap X hX) :=
  ⟨MaximalSpectrum.instCompactSpace,
    IsIntermediateSemialgebraicAlgebra.instT2SpaceMaximalSpectrum,
    { toIsInducing := (isEmbedding_boundedFixedMaximalMap X hX).toIsInducing
      dense := denseRange_boundedFixedMaximalMap X hX
      injective := injective_boundedFixedMaximalMap X hX }⟩

/-- Continuity of `m ↦ boundedResidueEval m f` on
`MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)` for every `f ∈ 𝒮*(X)`. -/
theorem continuous_boundedResidueEval (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (f : boundedSemialgebraicSubalgebra X hX) :
    Continuous fun m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX) ↦
      boundedResidueEval m f := by
  rw [continuous_iff_continuousAt]
  intro m₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let r₀ : ℝ := boundedResidueEval m₀ f
  let g : boundedSemialgebraicSubalgebra X hX :=
    (algebraMap ℝ (boundedSemialgebraicSubalgebra X hX) ε -
      |f - algebraMap ℝ (boundedSemialgebraicSubalgebra X hX) r₀|) ⊔ 0
  filter_upwards [(MaximalSpectrum.basicOpen g).isOpen.mem_nhds (by
    rw [SetLike.mem_coe, MaximalSpectrum.mem_basicOpen, mem_asIdeal_iff_boundedResidueEval_eq_zero,
      boundedResidueEval_sup, map_sub, boundedResidueEval_algebraMap, boundedResidueEval_abs,
      map_sub, boundedResidueEval_algebraMap, map_zero]
    change max (ε - |r₀ - r₀|) 0 ≠ 0
    rw [sub_self, abs_zero, sub_zero, max_eq_left hε.le]
    exact hε.ne')] with m hm
  rw [SetLike.mem_coe, MaximalSpectrum.mem_basicOpen, mem_asIdeal_iff_boundedResidueEval_eq_zero,
    boundedResidueEval_sup, map_sub, boundedResidueEval_algebraMap, boundedResidueEval_abs,
    map_sub, boundedResidueEval_algebraMap, map_zero] at hm
  change max (ε - |boundedResidueEval m f - r₀|) 0 ≠ 0 at hm
  rw [Real.dist_eq]
  by_contra hge
  push Not at hge
  exact hm (max_eq_right (sub_nonpos.mpr hge))

/-- Bundled continuous extension `C(MaximalSpectrum (boundedSemialgebraicSubalgebra X hX), ℝ)`
corresponding to `f ∈ 𝒮*(X)`. -/
noncomputable def boundedResidueEvalC (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (f : boundedSemialgebraicSubalgebra X hX) :
    C(MaximalSpectrum (boundedSemialgebraicSubalgebra X hX), ℝ) where
  toFun m := boundedResidueEval m f
  continuous_toFun := continuous_boundedResidueEval X hX f

/-- Definitional unfolding of `Semialgebraic.boundedResidueEvalC`. -/
lemma boundedResidueEvalC_def (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (f : boundedSemialgebraicSubalgebra X hX) :
    (boundedResidueEvalC X hX f : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX) → ℝ) =
      fun m ↦ boundedResidueEval m f := rfl

/-- Evaluation of `boundedResidueEvalC X hX f` at `m`. -/
@[simp, grind =]
theorem boundedResidueEvalC_apply (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (f : boundedSemialgebraicSubalgebra X hX)
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    boundedResidueEvalC X hX f m = boundedResidueEval m f := rfl

/-- `boundedResidueEvalC X hX f` extends `f` along `boundedFixedMaximalMap X hX`. -/
@[grind =]
theorem boundedResidueEvalC_boundedFixedMaximalMap (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (f : boundedSemialgebraicSubalgebra X hX) (x : ↥X) :
    boundedResidueEvalC X hX f (boundedFixedMaximalMap X hX x) = f.1 x :=
  boundedResidueEval_boundedFixedMaximalMap X hX f x

/-- **Semialgebraic completeness and minimality (`[FG4, 4.4.3]`)**: if `(K, j)` is a Hausdorff
compactification of `↥X` such that every `f : boundedSemialgebraicSubalgebra X hX` extends
continuously along `j`, then there exists a unique continuous surjection
`ρ : K → MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)` with
`ρ ∘ j = boundedFixedMaximalMap X hX`. -/
theorem existsUnique_continuous_comp_eq_boundedFixedMaximalMap
    (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) {K : Type*} [TopologicalSpace K]
    {j : ↥X → K} (hj : TopologicalSpace.IsHausdorffCompactification j)
    (hext : ∀ f : boundedSemialgebraicSubalgebra X hX, ∃ F : C(K, ℝ), F ∘ j = f.1) :
    ∃! ρ : K → MaximalSpectrum (boundedSemialgebraicSubalgebra X hX),
      Continuous ρ ∧ Function.Surjective ρ ∧ ρ ∘ j = boundedFixedMaximalMap X hX := by
  have hcompK : CompactSpace K := hj.compactSpace
  have ht2K : T2Space K := hj.t2Space
  choose extF hextF using hext
  have hext_pt : ∀ (f : boundedSemialgebraicSubalgebra X hX) (x : ↥X), extF f (j x) = f.1 x :=
    fun f x ↦ congrFun (hextF f) x
  have hext_unique : ∀ (f : boundedSemialgebraicSubalgebra X hX) (G : C(K, ℝ)),
      G ∘ j = f.1 → G = extF f := fun f G hG ↦
    DFunLike.coe_injective <| Continuous.ext_on hj.denseRange G.continuous (extF f).continuous
      fun _ ⟨x, hx⟩ ↦ hx ▸ (congrFun hG x).trans (hext_pt f x).symm
  let ψ : K → boundedSemialgebraicSubalgebra X hX →ₐ[ℝ] ℝ := fun k ↦
    { toFun := fun f ↦ extF f k
      map_one' := by
        have h1 : extF 1 = ContinuousMap.const K 1 :=
          (hext_unique 1 (ContinuousMap.const K 1) rfl).symm
        rw [h1]; rfl
      map_mul' := fun f g ↦ by
        have hmul : extF (f * g) = extF f * extF g :=
          (hext_unique (f * g) (extF f * extF g) (funext fun x ↦ by
            change extF f (j x) * extF g (j x) = f.1 x * g.1 x
            rw [hext_pt f x, hext_pt g x])).symm
        rw [hmul]; rfl
      map_zero' := by
        have h0 : extF 0 = ContinuousMap.const K 0 :=
          (hext_unique 0 (ContinuousMap.const K 0) rfl).symm
        rw [h0]; rfl
      map_add' := fun f g ↦ by
        have hadd : extF (f + g) = extF f + extF g :=
          (hext_unique (f + g) (extF f + extF g) (funext fun x ↦ by
            change extF f (j x) + extF g (j x) = f.1 x + g.1 x
            rw [hext_pt f x, hext_pt g x])).symm
        rw [hadd]; rfl
      commutes' := fun r ↦ by
        have hr : extF (algebraMap ℝ _ r) = ContinuousMap.const K r :=
          (hext_unique (algebraMap ℝ _ r) (ContinuousMap.const K r) rfl).symm
        rw [hr]; rfl }
  let ρ : K → MaximalSpectrum (boundedSemialgebraicSubalgebra X hX) := fun k ↦
    ⟨RingHom.ker (ψ k).toRingHom,
      RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨algebraMap ℝ _ r, (ψ k).commutes r⟩⟩
  have hρ_cont : Continuous ρ := by
    rw [MaximalSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
    rintro _ ⟨f, rfl⟩
    have hpre : ρ ⁻¹' (MaximalSpectrum.basicOpen f :
        Set (MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))) = {k : K | extF f k ≠ 0} := by
      ext k
      simp [ρ, ψ, MaximalSpectrum.mem_basicOpen, RingHom.mem_ker]
    rw [hpre]
    exact isOpen_ne.preimage (extF f).continuous
  have hρ_comp : ρ ∘ j = boundedFixedMaximalMap X hX := by
    funext x
    ext f
    simp only [Function.comp_apply, ρ, ψ, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, RingHom.mem_ker, boundedFixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff]
    exact Iff.of_eq (congrArg (· = 0) (hext_pt f x))
  have hρ_surj : Function.Surjective ρ := by
    rw [← Set.range_eq_univ]
    have hcl : IsClosed (Set.range ρ) := (isCompact_range hρ_cont).isClosed
    have hsub : Set.range (boundedFixedMaximalMap X hX) ⊆ Set.range ρ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨j x, congrFun hρ_comp x⟩
    exact Set.univ_subset_iff.mp
      ((denseRange_boundedFixedMaximalMap X hX).closure_range ▸ hcl.closure_subset_iff.mpr hsub)
  refine ⟨ρ, ⟨hρ_cont, hρ_surj, hρ_comp⟩, fun ρ' ⟨hρ'_cont, _, hρ'_comp⟩ ↦ ?_⟩
  exact Continuous.ext_on hj.denseRange hρ'_cont hρ_cont fun _ ⟨x, hx⟩ ↦
    hx ▸ (congrFun hρ'_comp x).trans (congrFun hρ_comp x).symm

end StoneCechCompactification

/-! ### 3. Maximal Ideals of `𝒮(X)` versus `𝒮*(X)` -/

section MaximalIdealCorrespondence

variable {σ : Type*}

/-- **Maximal spectrum correspondence (`[FG4, Thm. 3.5]`)**: for every maximal ideal `mStar` of
`boundedSemialgebraicSubalgebra X hX`, there exists a unique maximal ideal `m` of
`semialgebraicSubalgebra X hX` such that `m.asIdeal.comap (boundedToSemialgebraicAlgHom X hX) ≤
mStar.asIdeal`. -/
theorem existsUnique_isMaximal_semialgebraic_comap_le
    (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    ∃! m : MaximalSpectrum (semialgebraicSubalgebra X hX),
      m.asIdeal.comap (boundedToSemialgebraicAlgHom X hX).toRingHom ≤ mStar.asIdeal := by
  let ι := (boundedToSemialgebraicAlgHom X hX).toRingHom
  have hι_inj : Function.Injective ι := injective_boundedToSemialgebraicAlgHom X hX
  let M : Submonoid (semialgebraicSubalgebra X hX) := mStar.asIdeal.primeCompl.map ι
  have h0_notMem : (0 : semialgebraicSubalgebra X hX) ∉ M := by
    rintro ⟨a, ha, ha0⟩
    have ha_zero : a = 0 := hι_inj (ha0.trans (map_zero ι).symm)
    exact ha (ha_zero ▸ mStar.asIdeal.zero_mem)
  obtain ⟨P, hP_prime, _, hP_disj⟩ := (⊥ : Ideal _).exists_le_prime_disjoint M
    (Set.disjoint_left.mpr fun x hx0 hxM ↦
      h0_notMem ((Ideal.mem_bot.mp hx0) ▸ hxM))
  obtain ⟨Mmax, hMmax, hPM⟩ := P.exists_le_maximal hP_prime.ne_top
  let m : MaximalSpectrum (semialgebraicSubalgebra X hX) := ⟨Mmax, hMmax⟩
  have hP_comap : P.comap ι ≤ mStar.asIdeal := fun a ha ↦ by
    by_contra ha_not
    exact Set.disjoint_left.mp hP_disj ha ⟨a, ha_not, rfl⟩
  have hm_comap : m.asIdeal.comap ι ≤ mStar.asIdeal := by
    rcases IsIntermediateSemialgebraicAlgebra.prime_chain_of_le
      (hP_prime.comap ι) (m.isMaximal.isPrime.comap ι) mStar.isMaximal.isPrime
      (Ideal.comap_mono hPM) hP_comap with hle | hge
    · exact hle
    · have hne_top : m.asIdeal.comap ι ≠ ⊤ := fun htop ↦ by
        have h1 : (1 : boundedSemialgebraicSubalgebra X hX) ∈ m.asIdeal.comap ι := by
          rw [htop]; exact Submodule.mem_top
        exact m.isMaximal.ne_top (m.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)
      exact (mStar.isMaximal.eq_of_le hne_top hge).symm.le
  refine ⟨m, hm_comap, fun m' hm' ↦ ?_⟩
  by_contra hne
  have hcop : m'.asIdeal ⊔ m.asIdeal = ⊤ :=
    Ideal.IsMaximal.coprime_of_ne m'.isMaximal m.isMaximal (fun h ↦ hne (MaximalSpectrum.ext h))
  obtain ⟨f₁, hf₁, f₂, hf₂, hsum⟩ := Submodule.mem_sup.mp
    (hcop ▸ (Submodule.mem_top : (1 : semialgebraicSubalgebra X hX) ∈ ⊤))
  have hpos : ∀ x : ↥X, 0 < f₁.1 x ^ 2 + f₂.1 x ^ 2 := fun x ↦ by
    have h1 : f₁.1 x + f₂.1 x = 1 := congrArg (fun g : semialgebraicSubalgebra X hX ↦ g.1 x) hsum
    nlinarith [sq_nonneg (f₁.1 x), sq_nonneg (f₂.1 x), sq_nonneg (f₁.1 x - f₂.1 x)]
  have hd_semi : (⟨fun x ↦ (f₁.1 x ^ 2 + f₂.1 x ^ 2)⁻¹,
      ((f₁.1.continuous.pow 2).add (f₂.1.continuous.pow 2)).inv₀
        fun x ↦ (hpos x).ne'⟩ : C(↥X, ℝ)) ∈ semialgebraicSubalgebra X hX :=
    inv_mem_semialgebraicSubalgebra ((semialgebraicSubalgebra X hX).add_mem
      ((semialgebraicSubalgebra X hX).pow_mem f₁.2 2)
      ((semialgebraicSubalgebra X hX).pow_mem f₂.2 2)) fun x ↦ (hpos x).ne'
  let d : semialgebraicSubalgebra X hX := ⟨_, hd_semi⟩
  let u₁ : boundedSemialgebraicSubalgebra X hX :=
    ⟨⟨fun x ↦ f₁.1 x ^ 2 / (f₁.1 x ^ 2 + f₂.1 x ^ 2),
      (f₁.1.continuous.pow 2).div ((f₁.1.continuous.pow 2).add (f₂.1.continuous.pow 2))
        fun x ↦ (hpos x).ne'⟩,
      mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
        ⟨by
          have heq : (⟨fun x ↦ f₁.1 x ^ 2 / (f₁.1 x ^ 2 + f₂.1 x ^ 2),
              (f₁.1.continuous.pow 2).div ((f₁.1.continuous.pow 2).add (f₂.1.continuous.pow 2))
                fun x ↦ (hpos x).ne'⟩ : C(↥X, ℝ)) = (f₁ ^ 2 * d).1 := by
            ext x; simp [d, div_eq_mul_inv]
          exact heq ▸ ((semialgebraicSubalgebra X hX).mul_mem
            ((semialgebraicSubalgebra X hX).pow_mem f₁.2 2) hd_semi),
        1, fun x ↦ by
          have hp := hpos x
          rw [ContinuousMap.coe_mk, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hp,
            div_le_one hp]
          linarith [sq_nonneg (f₂.1 x)]⟩⟩
  let u₂ : boundedSemialgebraicSubalgebra X hX :=
    ⟨⟨fun x ↦ f₂.1 x ^ 2 / (f₁.1 x ^ 2 + f₂.1 x ^ 2),
      (f₂.1.continuous.pow 2).div ((f₁.1.continuous.pow 2).add (f₂.1.continuous.pow 2))
        fun x ↦ (hpos x).ne'⟩,
      mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
        ⟨by
          have heq : (⟨fun x ↦ f₂.1 x ^ 2 / (f₁.1 x ^ 2 + f₂.1 x ^ 2),
              (f₂.1.continuous.pow 2).div ((f₁.1.continuous.pow 2).add (f₂.1.continuous.pow 2))
                fun x ↦ (hpos x).ne'⟩ : C(↥X, ℝ)) = (f₂ ^ 2 * d).1 := by
            ext x; simp [d, div_eq_mul_inv]
          exact heq ▸ ((semialgebraicSubalgebra X hX).mul_mem
            ((semialgebraicSubalgebra X hX).pow_mem f₂.2 2) hd_semi),
        1, fun x ↦ by
          have hp := hpos x
          rw [ContinuousMap.coe_mk, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hp,
            div_le_one hp]
          linarith [sq_nonneg (f₁.1 x)]⟩⟩
  have hu₁_mem : u₁ ∈ mStar.asIdeal := by
    refine hm' ?_
    change ι u₁ ∈ m'.asIdeal
    have heq : ι u₁ = f₁ ^ 2 * d := Subtype.ext (ContinuousMap.ext fun x ↦ by
      change f₁.1 x ^ 2 / (f₁.1 x ^ 2 + f₂.1 x ^ 2) = f₁.1 x ^ 2 * (f₁.1 x ^ 2 + f₂.1 x ^ 2)⁻¹
      rw [div_eq_mul_inv])
    rw [heq, sq]
    exact m'.asIdeal.mul_mem_right d (m'.asIdeal.mul_mem_left f₁ hf₁)
  have hu₂_mem : u₂ ∈ mStar.asIdeal := by
    refine hm_comap ?_
    change ι u₂ ∈ m.asIdeal
    have heq : ι u₂ = f₂ ^ 2 * d := Subtype.ext (ContinuousMap.ext fun x ↦ by
      change f₂.1 x ^ 2 / (f₁.1 x ^ 2 + f₂.1 x ^ 2) = f₂.1 x ^ 2 * (f₁.1 x ^ 2 + f₂.1 x ^ 2)⁻¹
      rw [div_eq_mul_inv])
    rw [heq, sq]
    exact m.asIdeal.mul_mem_right d (m.asIdeal.mul_mem_left f₂ hf₂)
  have hu_sum : u₁ + u₂ = 1 := Subtype.ext (ContinuousMap.ext fun x ↦ by
    change f₁.1 x ^ 2 / (f₁.1 x ^ 2 + f₂.1 x ^ 2) + f₂.1 x ^ 2 / (f₁.1 x ^ 2 + f₂.1 x ^ 2) = 1
    rw [← add_div, div_self (hpos x).ne'])
  exact mStar.isMaximal.ne_top
    (mStar.asIdeal.eq_top_of_isUnit_mem (hu_sum ▸ mStar.asIdeal.add_mem hu₁_mem hu₂_mem) isUnit_one)

/-- The unique maximal ideal `m : MaximalSpectrum (semialgebraicSubalgebra X hX)` whose
contraction to `boundedSemialgebraicSubalgebra X hX` is contained in `mStar.asIdeal`. -/
noncomputable def boundedToSemialgebraicMaximal (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    MaximalSpectrum (semialgebraicSubalgebra X hX) :=
  (existsUnique_isMaximal_semialgebraic_comap_le X hX mStar).choose

/-- Definitional unfolding of `Semialgebraic.boundedToSemialgebraicMaximal`. -/
lemma boundedToSemialgebraicMaximal_def (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    boundedToSemialgebraicMaximal X hX mStar =
      (existsUnique_isMaximal_semialgebraic_comap_le X hX mStar).choose := rfl

/-- Contraction inclusion `(boundedToSemialgebraicMaximal X hX mStar).asIdeal.comap _ ≤
mStar.asIdeal`. -/
theorem comap_boundedToSemialgebraicMaximal_le (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    (boundedToSemialgebraicMaximal X hX mStar).asIdeal.comap
      (boundedToSemialgebraicAlgHom X hX).toRingHom ≤ mStar.asIdeal :=
  (existsUnique_isMaximal_semialgebraic_comap_le X hX mStar).choose_spec.1

/-- Uniqueness characterization of `Semialgebraic.boundedToSemialgebraicMaximal`. -/
theorem eq_boundedToSemialgebraicMaximal_of_comap_le {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    {m : MaximalSpectrum (semialgebraicSubalgebra X hX)}
    {mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)}
    (hm : m.asIdeal.comap (boundedToSemialgebraicAlgHom X hX).toRingHom ≤ mStar.asIdeal) :
    m = boundedToSemialgebraicMaximal X hX mStar :=
  (existsUnique_isMaximal_semialgebraic_comap_le X hX mStar).choose_spec.2 m hm

/-- The unique maximal over-ideal of the contraction of `boundedToSemialgebraicMaximal X hX mStar`
in the Gelfand ring `boundedSemialgebraicSubalgebra X hX` is `mStar`. -/
@[grind =]
theorem uniqueMaximal_comap_boundedToSemialgebraicMaximal
    (X : Set (σ → ℝ)) (hX : IsSemialgebraic X)
    (mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    (PrimeSpectrum.comap (boundedToSemialgebraicAlgHom X hX).toRingHom
      (boundedToSemialgebraicMaximal X hX mStar).toPrimeSpectrum).uniqueMaximal = mStar :=
  (PrimeSpectrum.eq_uniqueMaximal_of_le (comap_boundedToSemialgebraicMaximal_le X hX mStar)).symm

private theorem eq_fixedMaximalIdeal_bounded_of_distSq_mem [Fintype σ]
    {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))
    (p : ↥X) {g₀ : C(↥X, ℝ)} (hg₀ : g₀ ∈ boundedSemialgebraicSubalgebra X hX)
    (hg₀_val : ∀ z : ↥X,
      g₀ z = ‖WithLp.toLp 2 (z.1 - p.1)‖ ^ 2 / (1 + ‖WithLp.toLp 2 (z.1 - p.1)‖ ^ 2))
    (hg₀_mem : (⟨g₀, hg₀⟩ : boundedSemialgebraicSubalgebra X hX) ∈ mStar.asIdeal) :
    mStar.asIdeal = fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) p := by
  refine ((isMaximal_fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) p).eq_of_le
    mStar.isMaximal.ne_top fun w hw ↦ ?_).symm
  rw [mem_fixedMaximalIdeal_iff] at hw
  rw [mem_asIdeal_iff_boundedResidueEval_eq_zero]
  have hle_eps : ∀ ε : ℝ, 0 < ε → |boundedResidueEval mStar w| ≤ ε := fun ε hε ↦ by
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
      (w.1.continuous.continuousAt (x := p)) ε hε
    let δ₀ : ℝ := min δ 1
    have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_one
    obtain ⟨M, hM⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp w.2).2
    let C : ℝ := (|M| + ε + 1) * (1 + δ₀ ^ 2) / δ₀ ^ 2
    have hC : 0 ≤ C := by positivity
    let tail : boundedSemialgebraicSubalgebra X hX :=
      (|w| - algebraMap ℝ (boundedSemialgebraicSubalgebra X hX) ε) ⊔ 0
    have htail_le : ∀ z : ↥X,
        |tail.1 z| ≤
          |(algebraMap ℝ (boundedSemialgebraicSubalgebra X hX) C * ⟨g₀, hg₀⟩).1 z| := fun z ↦ by
      have htail_nn : 0 ≤ tail.1 z := le_max_right _ _
      have hrhs_nn : 0 ≤ C * g₀ z := mul_nonneg hC (by rw [hg₀_val]; positivity)
      rw [abs_of_nonneg htail_nn]
      change max (|w.1 z| - ε) 0 ≤ |C * g₀ z|
      rw [abs_of_nonneg hrhs_nn]
      refine max_le ?_ hrhs_nn
      by_cases hdist : dist z p < δ
      · have hw_lt : |w.1 z| < ε := by
          simpa [Real.dist_eq, hw] using hcont hdist
        linarith
      · push Not at hdist
        have hsum_ge : δ₀ ^ 2 ≤ ‖WithLp.toLp 2 (z.1 - p.1)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply]
          have hcoord_ex : ∃ i : σ, δ ≤ |z.1 i - p.1 i| := by
            by_contra hall
            push Not at hall
            exact hdist.not_gt ((dist_pi_lt_iff hδ).mpr fun i ↦ hall i)
          obtain ⟨i, hi⟩ := hcoord_ex
          have hsq_le : δ₀ ^ 2 ≤ (z.1 i - p.1 i) ^ 2 := by
            rw [← sq_abs (z.1 i - p.1 i)]
            exact pow_le_pow_left₀ hδ₀.le ((min_le_left δ 1).trans hi) 2
          exact hsq_le.trans (Finset.single_le_sum (f := fun j : σ ↦ (z.1 j - p.1 j) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
        have hg₀_ge : δ₀ ^ 2 / (1 + δ₀ ^ 2) ≤ g₀ z := by
          rw [hg₀_val]
          let s := ‖WithLp.toLp 2 (z.1 - p.1)‖ ^ 2
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hC_mul : |M| + ε + 1 ≤ C * g₀ z := by
          calc |M| + ε + 1 = C * (δ₀ ^ 2 / (1 + δ₀ ^ 2)) := by
                dsimp only [C]; field_simp [hδ₀.ne']
            _ ≤ C * g₀ z := mul_le_mul_of_nonneg_left hg₀_ge hC
        linarith [hM z, le_abs_self M]
    have htail_mem : tail ∈ mStar.asIdeal :=
      IsIntermediateSemialgebraicAlgebra.isAbsolutelyConvex_of_isPrime mStar.isMaximal.isPrime
        (fun z ↦ by
          change |tail.1 z| ≤
            |(algebraMap ℝ (boundedSemialgebraicSubalgebra X hX) C * ⟨g₀, hg₀⟩).1 z|
          exact htail_le z)
        (mStar.asIdeal.mul_mem_left _ hg₀_mem)
    rw [mem_asIdeal_iff_boundedResidueEval_eq_zero, boundedResidueEval_sup, map_sub,
      boundedResidueEval_abs, boundedResidueEval_algebraMap, map_zero] at htail_mem
    change max (|boundedResidueEval mStar w| - ε) 0 = 0 at htail_mem
    linarith [le_max_left (|boundedResidueEval mStar w| - ε) 0]
  refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
  by_contra hpos
  push Not at hpos
  have h1 := hle_eps (|boundedResidueEval mStar w| / 2) (half_pos hpos)
  linarith

/-- **Fixed-ideal characterization via contraction (`[FG4, Thm. 3.6]`)**: for finite `σ` and
maximal ideals `m` of `𝒮(X)` and `mStar` of `𝒮*(X)` with `m.asIdeal.comap _ ≤ mStar.asIdeal`,
`m.asIdeal` is fixed if and only if `m.asIdeal.comap _ = mStar.asIdeal`. -/
theorem isFixedSemialgIdeal_semialgebraic_iff_comap_eq [Finite σ]
    {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    {m : MaximalSpectrum (semialgebraicSubalgebra X hX)}
    {mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)}
    (hm : m.asIdeal.comap (boundedToSemialgebraicAlgHom X hX).toRingHom ≤ mStar.asIdeal) :
    IsFixedSemialgIdeal m.asIdeal ↔
      m.asIdeal.comap (boundedToSemialgebraicAlgHom X hX).toRingHom = mStar.asIdeal := by
  let ι := (boundedToSemialgebraicAlgHom X hX).toRingHom
  constructor
  · intro hfix
    obtain ⟨x, hx⟩ := eq_fixedMaximalIdeal_of_isMaximal_of_isFixedSemialgIdeal m.isMaximal hfix
    have hcomap_eq :
        m.asIdeal.comap ι = fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x := by
      ext f
      simp [hx, ι, mem_fixedMaximalIdeal_iff]
    rw [hcomap_eq] at hm ⊢
    exact (isMaximal_fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x).eq_of_le
      mStar.isMaximal.ne_top hm
  · intro hcomap
    let _ : Fintype σ := Fintype.ofFinite σ
    have hsurj : Function.Surjective
        (algebraMap ℝ (semialgebraicSubalgebra X hX ⧸ m.asIdeal)) := by
      intro q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      let g : boundedSemialgebraicSubalgebra X hX :=
        ⟨⟨fun x ↦ f.1 x / (1 + f.1 x ^ 2),
          f.1.continuous.div (continuous_const.add (f.1.continuous.pow 2))
            fun x ↦ (by positivity : (0 : ℝ) < 1 + f.1 x ^ 2).ne'⟩,
          mul_inv_one_add_sq_mem_boundedSemialgebraicSubalgebra f.2⟩
      let u : boundedSemialgebraicSubalgebra X hX :=
        ⟨⟨fun x ↦ (1 + f.1 x ^ 2)⁻¹,
          (continuous_const.add (f.1.continuous.pow 2)).inv₀
            fun x ↦ (by positivity : (0 : ℝ) < 1 + f.1 x ^ 2).ne'⟩,
          inv_one_add_sq_mem_boundedSemialgebraicSubalgebra f.2⟩
      let s : ℝ := boundedResidueEval mStar g
      let r : ℝ := boundedResidueEval mStar u
      have hr_ne : r ≠ 0 := by
        intro hr0
        have hu_mem : ι u ∈ m.asIdeal := by
          change u ∈ m.asIdeal.comap ι
          rw [hcomap, mem_asIdeal_iff_boundedResidueEval_eq_zero]
          exact hr0
        have hunit : IsUnit (ι u) := isUnit_iff_exists_inv.mpr ⟨1 + f ^ 2,
          Subtype.ext (ContinuousMap.ext fun x ↦ by
            change (1 + f.1 x ^ 2)⁻¹ * (1 + f.1 x ^ 2) = 1
            exact inv_mul_cancel₀ (by positivity : (1 : ℝ) + f.1 x ^ 2 ≠ 0))⟩
        exact m.isMaximal.ne_top (m.asIdeal.eq_top_of_isUnit_mem hu_mem hunit)
      have hg_diff : ι g - algebraMap ℝ (semialgebraicSubalgebra X hX) s ∈ m.asIdeal := by
        change g - algebraMap ℝ (boundedSemialgebraicSubalgebra X hX) s ∈ m.asIdeal.comap ι
        rw [hcomap, mem_asIdeal_iff_boundedResidueEval_eq_zero, map_sub,
          boundedResidueEval_algebraMap, sub_self]
      have hu_diff : ι u - algebraMap ℝ (semialgebraicSubalgebra X hX) r ∈ m.asIdeal := by
        change u - algebraMap ℝ (boundedSemialgebraicSubalgebra X hX) r ∈ m.asIdeal.comap ι
        rw [hcomap, mem_asIdeal_iff_boundedResidueEval_eq_zero, map_sub,
          boundedResidueEval_algebraMap, sub_self]
      refine ⟨s / r, ?_⟩
      change Ideal.Quotient.mk m.asIdeal (algebraMap ℝ (semialgebraicSubalgebra X hX) (s / r)) =
        Ideal.Quotient.mk m.asIdeal f
      rw [eq_comm, Ideal.Quotient.eq]
      have heq : f - algebraMap ℝ (semialgebraicSubalgebra X hX) (s / r) =
          (1 + f ^ 2) * ((ι g - algebraMap ℝ (semialgebraicSubalgebra X hX) s) -
            algebraMap ℝ (semialgebraicSubalgebra X hX) (s / r) *
              (ι u - algebraMap ℝ (semialgebraicSubalgebra X hX) r)) := by
        ext x
        have hpos : (1 : ℝ) + f.1 x ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + f.1 x ^ 2).ne'
        change f.1 x - s / r =
          (1 + f.1 x ^ 2) * ((f.1 x / (1 + f.1 x ^ 2) - s) - (s / r) * ((1 + f.1 x ^ 2)⁻¹ - r))
        field_simp [hpos, hr_ne]
        ring
      rw [heq]
      exact m.asIdeal.mul_mem_left (1 + f ^ 2) (m.asIdeal.sub_mem hg_diff
        (m.asIdeal.mul_mem_left _ hu_diff))
    have : Nontrivial (semialgebraicSubalgebra X hX ⧸ m.asIdeal) :=
      Ideal.Quotient.nontrivial_iff.mpr m.isMaximal.ne_top
    let e : (semialgebraicSubalgebra X hX ⧸ m.asIdeal) ≃ₐ[ℝ] ℝ :=
      (AlgEquiv.ofBijective (Algebra.ofId ℝ (semialgebraicSubalgebra X hX ⧸ m.asIdeal))
        ⟨(algebraMap ℝ _).injective, hsurj⟩).symm
    let φ : semialgebraicSubalgebra X hX →ₐ[ℝ] ℝ :=
      e.toAlgHom.comp (Ideal.Quotient.mkₐ ℝ m.asIdeal)
    have hkerφ : ∀ f : semialgebraicSubalgebra X hX, f ∈ m.asIdeal ↔ φ f = 0 := fun f ↦ by
      change f ∈ m.asIdeal ↔ e (Ideal.Quotient.mk m.asIdeal f) = 0
      rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
    let coord : σ → semialgebraicSubalgebra X hX := fun i ↦
      ⟨⟨fun x : ↥X ↦ x.1 i, (continuous_apply i).comp continuous_subtype_val⟩, by
        convert eval_mem_semialgebraicSubalgebra hX (MvPolynomial.X i) using 1
        ext x; simp⟩
    let p : σ → ℝ := fun i ↦ φ (coord i)
    let sumSq : semialgebraicSubalgebra X hX := ∑ i : σ, (coord i - algebraMap ℝ _ (p i)) ^ 2
    have hsumSq_mem : sumSq ∈ m.asIdeal := by
      rw [hkerφ]
      simp [sumSq, p, map_sum, map_pow, map_sub, AlgHom.commutes]
    have hpX : p ∈ X := by
      by_contra hp_not
      have hne_all : ∀ z : ↥X, sumSq.1 z ≠ 0 := fun z hz ↦ hp_not <| by
        have hzp : z.1 = p := funext fun i ↦ by
          have hi : (z.1 i - p i) ^ 2 = 0 := by
            have hsum_z : ∑ j : σ, (z.1 j - p j) ^ 2 = 0 := by
              simpa [sumSq, coord, ContinuousMap.coe_sum] using hz
            exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum_z i
              (Finset.mem_univ i)
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
        exact hzp ▸ z.2
      have hunit : IsUnit sumSq := isUnit_iff_exists_inv.mpr
        ⟨⟨⟨fun z ↦ (sumSq.1 z)⁻¹, sumSq.1.continuous.inv₀ hne_all⟩,
          inv_mem_semialgebraicSubalgebra sumSq.2 hne_all⟩,
          Subtype.ext (ContinuousMap.ext fun z ↦ mul_inv_cancel₀ (hne_all z))⟩
      exact m.isMaximal.ne_top (m.asIdeal.eq_top_of_isUnit_mem hsumSq_mem hunit)
    obtain ⟨g₀, hg₀, hg₀_val, _⟩ := distSq_div_one_add_mem_boundedSemialgebraicSubalgebra hX p
    have hg₀_in_m : ι ⟨g₀, hg₀⟩ ∈ m.asIdeal := by
      have hsumSq_nn : ∀ z : ↥X, 0 ≤ sumSq.1 z := fun z ↦ by
        simpa [sumSq, coord, ContinuousMap.coe_sum] using
          Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (z.1 i - p i)
      have heq : ι ⟨g₀, hg₀⟩ = sumSq * ⟨⟨fun z ↦ (1 + sumSq.1 z)⁻¹,
          (continuous_const.add sumSq.1.continuous).inv₀ fun z ↦ by
            have hnn := hsumSq_nn z; change (1 : ℝ) + sumSq.1 z ≠ 0; linarith⟩,
          inv_mem_semialgebraicSubalgebra
            ((semialgebraicSubalgebra X hX).add_mem (semialgebraicSubalgebra X hX).one_mem sumSq.2)
            fun z ↦ by
              have hnn := hsumSq_nn z; change (1 : ℝ) + sumSq.1 z ≠ 0; linarith⟩ :=
        Subtype.ext (ContinuousMap.ext fun z ↦ by
          have hnorm : ‖WithLp.toLp 2 (z.1 - p)‖ ^ 2 = sumSq.1 z := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [sumSq, coord, ContinuousMap.coe_sum, Real.norm_eq_abs, sq_abs]
          change g₀ z = sumSq.1 z * (1 + sumSq.1 z)⁻¹
          rw [hg₀_val, hnorm, div_eq_mul_inv])
      rw [heq]
      exact m.asIdeal.mul_mem_right _ hsumSq_mem
    have hmStar_fixed := eq_fixedMaximalIdeal_bounded_of_distSq_mem mStar ⟨p, hpX⟩ hg₀ hg₀_val
      (hcomap ▸ hg₀_in_m)
    refine isFixedSemialgIdeal_iff_exists_forall.mpr ⟨⟨p, hpX⟩, fun f hf ↦ ?_⟩
    let qf : boundedSemialgebraicSubalgebra X hX :=
      ⟨⟨fun z ↦ f.1 z / (1 + f.1 z ^ 2),
        f.1.continuous.div (continuous_const.add (f.1.continuous.pow 2))
          fun z ↦ (by positivity : (0 : ℝ) < 1 + f.1 z ^ 2).ne'⟩,
        mul_inv_one_add_sq_mem_boundedSemialgebraicSubalgebra f.2⟩
    have hqf_mem : qf ∈ mStar.asIdeal := by
      rw [← hcomap]
      change ι qf ∈ m.asIdeal
      have heq : ι qf = f * ⟨⟨fun z ↦ (1 + f.1 z ^ 2)⁻¹,
          (continuous_const.add (f.1.continuous.pow 2)).inv₀
            fun z ↦ (by positivity : (0 : ℝ) < 1 + f.1 z ^ 2).ne'⟩,
          (inv_one_add_sq_mem_boundedSemialgebraicSubalgebra f.2).1⟩ :=
        Subtype.ext (ContinuousMap.ext fun z ↦ by
          change f.1 z / (1 + f.1 z ^ 2) = f.1 z * (1 + f.1 z ^ 2)⁻¹
          rw [div_eq_mul_inv])
      rw [heq]
      exact m.asIdeal.mul_mem_right _ hf
    rw [hmStar_fixed, mem_fixedMaximalIdeal_iff] at hqf_mem
    change f.1 ⟨p, hpX⟩ / (1 + f.1 ⟨p, hpX⟩ ^ 2) = 0 at hqf_mem
    exact (div_eq_zero_iff.mp hqf_mem).resolve_right
      (by positivity : (0 : ℝ) < 1 + f.1 ⟨p, hpX⟩ ^ 2).ne'

/-- **Fixed-ideal correspondence (`[FG4, Thm. 3.7]`)**: for finite `σ` and maximal ideals `m` of
`𝒮(X)` and `mStar` of `𝒮*(X)` with `m.asIdeal.comap _ ≤ mStar.asIdeal`, `m.asIdeal` is fixed if
and only if `mStar.asIdeal` is fixed. -/
theorem isFixedSemialgIdeal_semialgebraic_iff_isFixedSemialgIdeal_bounded [Finite σ]
    {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    {m : MaximalSpectrum (semialgebraicSubalgebra X hX)}
    {mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)}
    (hm : m.asIdeal.comap (boundedToSemialgebraicAlgHom X hX).toRingHom ≤ mStar.asIdeal) :
    IsFixedSemialgIdeal m.asIdeal ↔ IsFixedSemialgIdeal mStar.asIdeal := by
  constructor
  · intro hfix
    have hcomap := (isFixedSemialgIdeal_semialgebraic_iff_comap_eq hm).mp hfix
    obtain ⟨x, hx⟩ := eq_fixedMaximalIdeal_of_isMaximal_of_isFixedSemialgIdeal m.isMaximal hfix
    have hmStar_eq : mStar.asIdeal =
        fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x := by
      rw [← hcomap]
      ext f
      simp [hx, mem_fixedMaximalIdeal_iff]
    exact hmStar_eq ▸ isFixedSemialgIdeal_fixedMaximalIdeal _ x
  · intro hfixStar
    obtain ⟨x, hx⟩ := eq_fixedMaximalIdeal_of_isMaximal_of_isFixedSemialgIdeal
      mStar.isMaximal hfixStar
    let m₀ : MaximalSpectrum (semialgebraicSubalgebra X hX) :=
      ⟨fixedMaximalIdeal (semialgebraicSubalgebra X hX) x,
        isMaximal_fixedMaximalIdeal (semialgebraicSubalgebra X hX) x⟩
    have hm₀ : m₀.asIdeal.comap (boundedToSemialgebraicAlgHom X hX).toRingHom ≤ mStar.asIdeal := by
      rw [hx]
      intro f hf
      simpa [m₀, mem_fixedMaximalIdeal_iff] using hf
    have heq : m = m₀ := (eq_boundedToSemialgebraicMaximal_of_comap_le hm).trans
      (eq_boundedToSemialgebraicMaximal_of_comap_le hm₀).symm
    rw [heq]
    exact isFixedSemialgIdeal_fixedMaximalIdeal _ x

end MaximalIdealCorrespondence

/-! ### 4. Domain-Authentic Witnesses -/

section Witnesses

/-- Positive witness on `[0, 1] ⊆ ℝ`: `boundedFixedMaximalMap` induces a homeomorphism from
`[0, 1]` onto `MaximalSpectrum (boundedSemialgebraicSubalgebra [0, 1])`. -/
noncomputable def unitIntervalFinOneHomeomorphBoundedMaximalSpectrum :
    ↥({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ)) ≃ₜ
      MaximalSpectrum (boundedSemialgebraicSubalgebra
        ({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ))
        isSemialgebraic_unitIntervalFinOne) :=
  have : CompactSpace ↥({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ)) :=
    isCompact_iff_compactSpace.mp isCompact_unitIntervalFinOne
  (isHausdorffCompactification_boundedFixedMaximalMap
    ({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ))
    isSemialgebraic_unitIntervalFinOne).homeomorphOfCompactSpace

/-- Positive witness on `[0, 1] ⊆ ℝ`: every maximal ideal `mStar` of `𝒮*([0, 1])` and its
unique corresponding maximal ideal `m` of `𝒮([0, 1])` are fixed with
`m.asIdeal.comap _ = mStar.asIdeal`. -/
theorem isFixedSemialgIdeal_unitIntervalFinOne_correspondence
    (mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra
      ({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ))
      isSemialgebraic_unitIntervalFinOne)) :
    let m := boundedToSemialgebraicMaximal
      ({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ))
      isSemialgebraic_unitIntervalFinOne mStar
    m.asIdeal.comap (boundedToSemialgebraicAlgHom _ _).toRingHom = mStar.asIdeal ∧
      IsFixedSemialgIdeal m.asIdeal ∧ IsFixedSemialgIdeal mStar.asIdeal := by
  intro m
  have hfixStar : IsFixedSemialgIdeal mStar.asIdeal :=
    isFixedSemialgIdeal_unitIntervalFinOne mStar.isMaximal
  have hfix : IsFixedSemialgIdeal m.asIdeal :=
    (isFixedSemialgIdeal_semialgebraic_iff_isFixedSemialgIdeal_bounded
      (comap_boundedToSemialgebraicMaximal_le _ _ mStar)).mpr hfixStar
  exact ⟨(isFixedSemialgIdeal_semialgebraic_iff_comap_eq
      (comap_boundedToSemialgebraicMaximal_le _ _ mStar)).mp hfix, hfix, hfixStar⟩

/-- Negative witness on `ℝ` (`Set.univ : Set (Fin 1 → ℝ)`): there exists a free maximal ideal
`mStar` of `𝒮*(ℝ)` in the compactification remainder of `boundedFixedMaximalMap` whose unique
corresponding maximal ideal `m` of `𝒮(ℝ)` is also free and satisfies
`m.asIdeal.comap _ ≠ mStar.asIdeal`. -/
theorem exists_free_maximal_bounded_and_semialgebraic_univ_finOne :
    ∃ (mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra
        (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ))
      (m : MaximalSpectrum (semialgebraicSubalgebra
        (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ)),
      ¬ IsFixedSemialgIdeal mStar.asIdeal ∧
      mStar ∈ TopologicalSpace.compactificationRemainder
        (boundedFixedMaximalMap (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ) ∧
      m.asIdeal.comap (boundedToSemialgebraicAlgHom
        (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ).toRingHom ≤ mStar.asIdeal ∧
      ¬ IsFixedSemialgIdeal m.asIdeal ∧
      m.asIdeal.comap (boundedToSemialgebraicAlgHom
        (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ).toRingHom ≠ mStar.asIdeal := by
  obtain ⟨MStar, hMStar, hfreeStar⟩ :=
    exists_isMaximal_not_isFixedSemialgIdeal_univ_finOne
      (A := boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ)
  let mStar : MaximalSpectrum (boundedSemialgebraicSubalgebra
      (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ) := ⟨MStar, hMStar⟩
  let m := boundedToSemialgebraicMaximal
    (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ mStar
  have hm_le := comap_boundedToSemialgebraicMaximal_le
    (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ mStar
  have hfree : ¬ IsFixedSemialgIdeal m.asIdeal := fun hfix ↦
    hfreeStar ((isFixedSemialgIdeal_semialgebraic_iff_isFixedSemialgIdeal_bounded hm_le).mp hfix)
  have hne_comap : m.asIdeal.comap (boundedToSemialgebraicAlgHom
      (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ).toRingHom ≠ mStar.asIdeal := fun heq ↦
    hfree ((isFixedSemialgIdeal_semialgebraic_iff_comap_eq hm_le).mpr heq)
  have hrem : mStar ∈ TopologicalSpace.compactificationRemainder
      (boundedFixedMaximalMap (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ) := by
    rintro ⟨x, hx⟩
    have hfix : IsFixedSemialgIdeal mStar.asIdeal := by
      rw [← hx]
      exact isFixedSemialgIdeal_fixedMaximalIdeal _ x
    exact hfreeStar hfix
  exact ⟨mStar, m, hfreeStar, hrem, hm_le, hfree, hne_comap⟩

/-- Boundary dimension drop witness on `(0, 1) ⊆ ℝ`: the open interval `(0, 1)` is nonempty and
semialgebraic with `semialgebraicDim (closure (0, 1) \ (0, 1)) < semialgebraicDim (0, 1)`, and
its semialgebraic Stone--Čech compactification has nonempty remainder. -/
theorem semialgebraicDim_closure_sdiff_openUnitIntervalFinOne :
    let I : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < 1}
    ∃ hI : IsSemialgebraic I,
      semialgebraicDim (_root_.closure I \ I) < semialgebraicDim I ∧
      (TopologicalSpace.compactificationRemainder (boundedFixedMaximalMap I hI)).Nonempty := by
  intro I
  have h1 : IsSemialgebraic {x : Fin 1 → ℝ | 0 < x 0} := by
    simpa using isSemialgebraic_eval_pos (X 0 : MvPolynomial (Fin 1) ℝ)
  have h2 : IsSemialgebraic {x : Fin 1 → ℝ | x 0 < 1} := by
    convert isSemialgebraic_eval_pos (1 - X 0 : MvPolynomial (Fin 1) ℝ) using 1
    ext x; simp [sub_pos]
  have hI : IsSemialgebraic I := h1.inter h2
  have hne : I.Nonempty := ⟨fun _ ↦ 1 / 2, by norm_num, by norm_num⟩
  have hnot_comp : ¬ IsCompact I := by
    intro hcomp
    have hmem_cl : (0 : Fin 1 → ℝ) ∈ _root_.closure I := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
      refine ⟨fun _ ↦ δ, ⟨hδ, (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
      rw [dist_pi_lt_iff hε]
      intro i
      fin_cases i
      simp only [Pi.zero_apply, dist_zero, Real.norm_eq_abs, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have h0I : (0 : Fin 1 → ℝ) ∈ I := hcomp.isClosed.closure_subset hmem_cl
    have h0_pos : (0 : ℝ) < 0 := h0I.1
    exact lt_irrefl _ h0_pos
  have hrem_ne :
      (TopologicalSpace.compactificationRemainder (boundedFixedMaximalMap I hI)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, TopologicalSpace.compactificationRemainder_def,
      Set.compl_empty_iff] at hemp
    have hcomp_cod : CompactSpace
        (MaximalSpectrum (boundedSemialgebraicSubalgebra I hI)) :=
      MaximalSpectrum.instCompactSpace
    let e : ↥I ≃ₜ MaximalSpectrum (boundedSemialgebraicSubalgebra I hI) :=
      (isEmbedding_boundedFixedMaximalMap I hI).toHomeomorphOfSurjective
        (Set.range_eq_univ.mp hemp)
    exact hnot_comp (isCompact_iff_compactSpace.mpr e.symm.compactSpace)
  exact ⟨hI, hI.semialgebraicDim_closure_sdiff_lt hne, hrem_ne⟩

end Witnesses

end Semialgebraic
