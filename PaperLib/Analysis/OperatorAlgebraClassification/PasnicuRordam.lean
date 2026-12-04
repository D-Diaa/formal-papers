module

public import PaperLib.Analysis.CStarAlgebra.CuntzKrieger.Simplicity
public import PaperLib.Analysis.OperatorAlgebraClassification.K0Liftable

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Pasnicu–Rørdam Base Cases, Cuntz Algebra Models, and Sharpness Witnesses

Unconditional (under standard Lean axioms) base-case, isomorphism, and hypothesis-sharpness
witnesses for real rank zero, topological dimension zero, $K_0$-liftability, pure infiniteness,
and concrete Cuntz algebra models $\mathcal{O}_2$ and $\mathcal{O}_\infty$ (Pasnicu–Rørdam 2007,
*J. Reine Angew. Math.* **613**, 51–73; Cuntz 1977, *Comm. Math. Phys.* **57**, 173–185).

## Main declarations

- Base-case, isomorphism, and hypothesis-sharpness witnesses (under standard Lean axioms):
  - `CStarAlgebra.pasnicu_rordam_finiteDim_and_product_base_cases`
  - `CStarAlgebra.pasnicu_rordam_unitInterval_and_circle_sharpness`
  - `CStarAlgebra.pasnicu_rordam_spatialTensor_base_cases`
  - `CStarAlgebra.cuntzAlgebraTwoEquivCuntzO2`,
    `CStarAlgebra.cuntzAlgebraTwoEquivCuntzO2_gen_zero`,
    `CStarAlgebra.cuntzAlgebraTwoEquivCuntzO2_gen_one`,
    `CStarAlgebra.cuntzAlgebraTwoEquivCuntzO2_symm_gen1`,
    `CStarAlgebra.cuntzAlgebraTwoEquivCuntzO2_symm_gen2`,
    `CStarAlgebra.separableSpace_cuntzAlgebra_two`
  - `CStarAlgebra.isSimpleCStarAlgebra_cuntzO2`
  - `CStarAlgebra.isEmpty_starAlgEquiv_cuntzO2_complex`
  - `CStarAlgebra.isEmpty_starAlgEquiv_cuntzOInfty_complex`
  - `CStarAlgebra.isEmpty_tracialStateSpace_cuntzOInfty`
  - `CStarAlgebra.pasnicu_rordam_tensor_hypotheses_nonvacuous`
-/

public section

open TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace CStarAlgebra

/-! ### Section 1: Base-Case, Isomorphism, and Sharpness Witnesses (under standard Lean axioms) -/

section StandardAxiomsWitnesses

/-- **Under standard Lean axioms, finite-dimensional and product base cases / pure-infiniteness
sharpness**: $\mathbb{C}$, every matrix algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$), and
$\mathbb{C} \times \mathbb{C}$ are separable, have real rank zero, have topological dimension zero,
and are $K_0$-liftable, yet none of them is purely infinite. -/
theorem pasnicu_rordam_finiteDim_and_product_base_cases (k : ℕ) (hk : 1 ≤ k) :
    (SeparableSpace ℂ ∧ HasRealRankZero ℂ ∧ HasTopologicalDimensionZero ℂ ∧
      IsK0Liftable ℂ ∧ ¬ IsPurelyInfinite ℂ) ∧
    (SeparableSpace (CStarMatrix (Fin k) (Fin k) ℂ) ∧
      HasRealRankZero (CStarMatrix (Fin k) (Fin k) ℂ) ∧
      HasTopologicalDimensionZero (CStarMatrix (Fin k) (Fin k) ℂ) ∧
      IsK0Liftable (CStarMatrix (Fin k) (Fin k) ℂ) ∧
      ¬ IsPurelyInfinite (CStarMatrix (Fin k) (Fin k) ℂ)) ∧
    (SeparableSpace (ℂ × ℂ) ∧ HasRealRankZero (ℂ × ℂ) ∧
      HasTopologicalDimensionZero (ℂ × ℂ) ∧ IsK0Liftable (ℂ × ℂ) ∧
      ¬ IsPurelyInfinite (ℂ × ℂ)) := by
  have hnotPI_prod : ¬ IsPurelyInfinite (ℂ × ℂ) := fun hPI ↦ by
    have : IsClosed ((⊥ : TwoSidedIdeal (ℂ × ℂ)) : Set (ℂ × ℂ)) := by
      have hset : ((⊥ : TwoSidedIdeal (ℂ × ℂ)) : Set (ℂ × ℂ)) = {0} :=
        Set.ext fun _ ↦ TwoSidedIdeal.mem_bot _
      rw [hset]; exact isClosed_singleton
    have hbot : (⊥ : TwoSidedIdeal (ℂ × ℂ)) ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : ℂ × ℂ) ∈ (⊥ : TwoSidedIdeal (ℂ × ℂ)) := by rw [htop]; trivial
      exact one_ne_zero (congrArg Prod.fst ((TwoSidedIdeal.mem_bot _).mp h1))
    obtain ⟨x, y, hxy⟩ := hPI.1 ⊥ hbot
    obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective (⊥ : TwoSidedIdeal _) x
    obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective (⊥ : TwoSidedIdeal _) y
    exact hxy (by rw [← map_mul, ← map_mul, mul_comm])
  have hsep_mat : SeparableSpace (CStarMatrix (Fin k) (Fin k) ℂ) := by
    let f : (Fin k → Fin k → ℂ) →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
      { toFun := CStarMatrix.ofMatrix, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hsurj : Function.Surjective f := CStarMatrix.ofMatrix.surjective
    exact hsurj.denseRange.separableSpace (LinearMap.continuous_of_finiteDimensional f)
  exact ⟨⟨inferInstance, hasRealRankZero_complex, hasTopologicalDimensionZero_complex,
      isK0Liftable_complex, not_isPurelyInfinite_complex⟩,
    ⟨hsep_mat, hasRealRankZero_cstarMatrix k, hasTopologicalDimensionZero_cstarMatrix k,
      isK0Liftable_cstarMatrix hk, not_isPurelyInfinite_cstarMatrix hk⟩,
    ⟨inferInstance, hasRealRankZero_prod_iff.mpr ⟨hasRealRankZero_complex, hasRealRankZero_complex⟩,
      hasTopologicalDimensionZero_complex_prod, isK0Liftable_complex_prod, hnotPI_prod⟩⟩

/-- **Under standard Lean axioms, continuous-function sharpness witnesses**: $C([0, 1],
\mathbb{C})$ and $C(\mathbb{T}, \mathbb{C})$ are separable and fail topological dimension zero;
$C([0, 1], \mathbb{C})$ fails $K_0$-liftability; $C(\mathbb{T}, \mathbb{C})$ fails pure
infiniteness; and for the concrete Cuntz algebras `CuntzO2` and `CuntzOInfty`, neither
$C([0, 1], D)$ nor $C(\mathbb{T}, D)$ has real rank zero. -/
theorem pasnicu_rordam_unitInterval_and_circle_sharpness :
    SeparableSpace C(unitInterval, ℂ) ∧ SeparableSpace C(Circle, ℂ) ∧
      ¬ HasTopologicalDimensionZero C(unitInterval, ℂ) ∧
      ¬ HasTopologicalDimensionZero C(Circle, ℂ) ∧
      ¬ IsK0Liftable C(unitInterval, ℂ) ∧
      ¬ IsPurelyInfinite C(Circle, ℂ) ∧
      ¬ HasRealRankZero C(unitInterval, CuntzO2.{0}) ∧
      ¬ HasRealRankZero C(Circle, CuntzO2.{0}) ∧
      ¬ HasRealRankZero C(unitInterval, CuntzOInfty.{0}) ∧
      ¬ HasRealRankZero C(Circle, CuntzOInfty.{0}) :=
  ⟨inferInstance, inferInstance,
    not_hasTopologicalDimensionZero_continuousMap_unitInterval,
    not_hasTopologicalDimensionZero_continuousMap_circle,
    not_isK0Liftable_continuousMap_unitInterval,
    not_isPurelyInfinite_continuousMap_circle,
    not_hasRealRankZero_continuousMap_unitInterval CuntzO2.{0},
    not_hasRealRankZero_continuousMap_circle CuntzO2.{0},
    not_hasRealRankZero_continuousMap_unitInterval CuntzOInfty.{0},
    not_hasRealRankZero_continuousMap_circle CuntzOInfty.{0}⟩

/-- **Under standard Lean axioms, spatial tensor and Cuntz generator base cases**: for every
complex $C^*$-algebra `D : Type`, scalar multiplication realizes $\mathbb{C} \otimes_{\min} D
\cong D$; for every pair `A, B : Type u`, `(SpatialTensorProduct A B, SpatialTensorProduct.tmul
A B)` realizes $A \otimes_{\min} B$; and `CuntzO2.{u}` (resp. `CuntzOInfty.{u}`) admits a
concrete Cuntz $\mathcal{O}_2$ generator pair with empty tracial state space (resp. Cuntz
$\mathcal{O}_\infty$ generator sequence). -/
theorem pasnicu_rordam_spatialTensor_base_cases.{u} :
    (∀ (D : Type) [NonUnitalCStarAlgebra D],
      PaperLib.IsSpatialCStarTensorProduct ℂ D D (LinearMap.lsmul ℂ D)) ∧
    (∀ (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
      PaperLib.IsSpatialCStarTensorProduct A B (SpatialTensorProduct A B)
        (SpatialTensorProduct.tmul A B)) ∧
    IsCuntzO2GeneratorPair CuntzO2.gen1.{u} CuntzO2.gen2.{u} ∧
    IsEmpty (TracialStateSpace CuntzO2.{u}) ∧
    IsCuntzOInftyGeneratorSeq CuntzOInfty.gen.{u} :=
  ⟨fun D _ ↦ isSpatialCStarTensorProduct_complex_left D,
   fun A B _ _ ↦ isSpatialCStarTensorProduct_spatialTensorProduct A B,
   CuntzO2.isCuntzO2GeneratorPair,
   isEmpty_tracialStateSpace_of_isCuntzO2GeneratorPair CuntzO2.isCuntzO2GeneratorPair,
   CuntzOInfty.isCuntzOInftyGeneratorSeq⟩

/-- **Under standard Lean axioms**, the universal Cuntz algebra
`PaperLib.CuntzKrieger.CuntzAlgebra.{u} 2` is $*$-isomorphic to the concrete shift model
`CuntzO2.{u}` in every universe `u`. -/
noncomputable def cuntzAlgebraTwoEquivCuntzO2.{u} :
    PaperLib.CuntzKrieger.CuntzAlgebra.{u} 2 ≃⋆ₐ[ℂ] CuntzO2.{u} := by
  let S : Fin 2 → CuntzO2.{u} := ![CuntzO2.gen1.{u}, CuntzO2.gen2.{u}]
  let S₀ := (StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure
  let e1 : PaperLib.CuntzKrieger.CuntzAlgebra.{u} 2 ≃⋆ₐ[ℂ] S₀ :=
    PaperLib.CuntzKrieger.CuntzAlgebra.equivAdjoin (n := 2) (by decide)
      CuntzO2.isCuntzO2GeneratorPair.{u}.isCuntzFamily
  let φ : CuntzO2.{u} →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    { toFun := fun x ↦ x.down.1
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hφ_inj : Function.Injective φ := hφ_iso.injective
  have hS₀_closed : IsClosed (S₀ : Set CuntzO2.{u}) := StarSubalgebra.isClosed_topologicalClosure _
  have hT_closed : IsClosed ((S₀.map φ : StarSubalgebra ℂ _) :
      Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [StarSubalgebra.coe_map]
    exact hφ_iso.isClosedEmbedding.isClosed_iff_image_isClosed.mp hS₀_closed
  have hcuntz_le : cuntzO2Subalgebra ≤ S₀.map φ :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le fun z hz ↦ by
        rcases hz with rfl | rfl
        · refine ⟨CuntzO2.gen1.{u}, StarSubalgebra.le_topologicalClosure _
            (StarAlgebra.subset_adjoin ℂ _ ⟨0, rfl⟩), rfl⟩
        · refine ⟨CuntzO2.gen2.{u}, StarSubalgebra.le_topologicalClosure _
            (StarAlgebra.subset_adjoin ℂ _ ⟨1, rfl⟩), rfl⟩)
      hT_closed
  have hS₀_univ : ∀ x : CuntzO2.{u}, x ∈ S₀ := fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := hcuntz_le x.down.2
    exact hφ_inj hyx ▸ hy
  let e2 : S₀ ≃⋆ₐ[ℂ] CuntzO2.{u} :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, hS₀_univ x⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  exact e1.trans e2

/-- Image of the first generator under `cuntzAlgebraTwoEquivCuntzO2`. -/
@[simp, grind =]
theorem cuntzAlgebraTwoEquivCuntzO2_gen_zero.{u} :
    cuntzAlgebraTwoEquivCuntzO2.{u} (PaperLib.CuntzKrieger.CuntzAlgebra.gen.{u} 2 0) =
      CuntzO2.gen1.{u} := by
  dsimp only [cuntzAlgebraTwoEquivCuntzO2]
  exact congrArg Subtype.val
    (PaperLib.CuntzKrieger.CuntzAlgebra.equivAdjoin_gen (n := 2) (by decide)
      CuntzO2.isCuntzO2GeneratorPair.{u}.isCuntzFamily 0)

/-- Image of the second generator under `cuntzAlgebraTwoEquivCuntzO2`. -/
@[simp, grind =]
theorem cuntzAlgebraTwoEquivCuntzO2_gen_one.{u} :
    cuntzAlgebraTwoEquivCuntzO2.{u} (PaperLib.CuntzKrieger.CuntzAlgebra.gen.{u} 2 1) =
      CuntzO2.gen2.{u} := by
  dsimp only [cuntzAlgebraTwoEquivCuntzO2]
  exact congrArg Subtype.val
    (PaperLib.CuntzKrieger.CuntzAlgebra.equivAdjoin_gen (n := 2) (by decide)
      CuntzO2.isCuntzO2GeneratorPair.{u}.isCuntzFamily 1)

/-- Image of `CuntzO2.gen1` under `cuntzAlgebraTwoEquivCuntzO2.symm`. -/
@[simp, grind =]
theorem cuntzAlgebraTwoEquivCuntzO2_symm_gen1.{u} :
    cuntzAlgebraTwoEquivCuntzO2.{u}.symm CuntzO2.gen1.{u} =
      PaperLib.CuntzKrieger.CuntzAlgebra.gen.{u} 2 0 :=
  cuntzAlgebraTwoEquivCuntzO2.{u}.symm_apply_eq.mpr cuntzAlgebraTwoEquivCuntzO2_gen_zero.{u}.symm

/-- Image of `CuntzO2.gen2` under `cuntzAlgebraTwoEquivCuntzO2.symm`. -/
@[simp, grind =]
theorem cuntzAlgebraTwoEquivCuntzO2_symm_gen2.{u} :
    cuntzAlgebraTwoEquivCuntzO2.{u}.symm CuntzO2.gen2.{u} =
      PaperLib.CuntzKrieger.CuntzAlgebra.gen.{u} 2 1 :=
  cuntzAlgebraTwoEquivCuntzO2.{u}.symm_apply_eq.mpr cuntzAlgebraTwoEquivCuntzO2_gen_one.{u}.symm

/-- **Under standard Lean axioms**, the universal Cuntz algebra
`PaperLib.CuntzKrieger.CuntzAlgebra.{u} 2` is separable. -/
theorem separableSpace_cuntzAlgebra_two.{u} :
    SeparableSpace (PaperLib.CuntzKrieger.CuntzAlgebra.{u} 2) :=
  cuntzAlgebraTwoEquivCuntzO2.{u}.symm.surjective.denseRange.separableSpace
    (StarAlgEquiv.isometry cuntzAlgebraTwoEquivCuntzO2.{u}.symm).continuous

/-- **Under standard Lean axioms, simplicity of `CuntzO2.{u}`**: the concrete Cuntz algebra model
`CuntzO2.{u}` on $\ell^2(\mathbb{N}, \mathbb{C})$ is $*$-isomorphic to
`PaperLib.CuntzKrieger.CuntzAlgebra.{u} 2` and is therefore a simple $C^*$-algebra. -/
theorem isSimpleCStarAlgebra_cuntzO2.{u} : IsSimpleCStarAlgebra CuntzO2.{u} :=
  (cuntzAlgebraTwoEquivCuntzO2.{u}.isSimpleCStarAlgebra_iff).mp
    (PaperLib.CuntzKrieger.CuntzAlgebra.isSimpleCStarAlgebra (n := 2) (by decide))

private lemma isEmpty_starAlgEquiv_complex_of_orth_isometries {A : Type*} [CStarAlgebra A]
    {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (h12 : star s₁ * s₂ = 0) :
    IsEmpty (A ≃⋆ₐ[ℂ] ℂ) :=
  ⟨fun e ↦ by
    have hs1 : star (e s₁) * e s₁ = 1 := by rw [← map_star, ← map_mul, h1, map_one]
    have hs2 : star (e s₂) * e s₂ = 1 := by rw [← map_star, ← map_mul, h2, map_one]
    have hs12 : star (e s₁) * e s₂ = 0 := by rw [← map_star, ← map_mul, h12, map_zero]
    have hne1 : star (e s₁) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hs1; exact zero_ne_one hs1
    have hne2 : e s₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hs2; exact zero_ne_one hs2
    exact mul_ne_zero hne1 hne2 hs12⟩

/-- **Under standard Lean axioms**, `CuntzO2.{u}` is not $*$-isomorphic to $\mathbb{C}$. -/
theorem isEmpty_starAlgEquiv_cuntzO2_complex.{u} : IsEmpty (CuntzO2.{u} ≃⋆ₐ[ℂ] ℂ) :=
  have h := CuntzO2.isCuntzO2GeneratorPair.{u}
  isEmpty_starAlgEquiv_complex_of_orth_isometries h.1 h.2.1 h.star_mul_eq_zero.1

/-- **Under standard Lean axioms**, `CuntzOInfty.{u}` is not $*$-isomorphic to $\mathbb{C}$. -/
theorem isEmpty_starAlgEquiv_cuntzOInfty_complex.{u} : IsEmpty (CuntzOInfty.{u} ≃⋆ₐ[ℂ] ℂ) :=
  have h := CuntzOInfty.isCuntzOInftyGeneratorSeq.{u}
  isEmpty_starAlgEquiv_complex_of_orth_isometries (h.1 0) (h.1 1) (h.2 0 1 (by decide))

/-- **Under standard Lean axioms**, the concrete Cuntz algebra `CuntzOInfty.{u}` admits no
tracial states. -/
theorem isEmpty_tracialStateSpace_cuntzOInfty.{u} :
    IsEmpty (TracialStateSpace CuntzOInfty.{u}) :=
  ⟨fun τ ↦ by
    have h := CuntzOInfty.isCuntzOInftyGeneratorSeq.{u}
    let s₀ := CuntzOInfty.gen.{u} 0
    let s₁ := CuntzOInfty.gen.{u} 1
    have hs0 : star s₀ * s₀ = 1 := h.1 0
    have hs1 : star s₁ * s₁ = 1 := h.1 1
    have h01 : star s₀ * s₁ = 0 := h.2 0 1 (by decide)
    have h10 : star s₁ * s₀ = 0 := h.2 1 0 (by decide)
    let p₀ := s₀ * star s₀
    let p₁ := s₁ * star s₁
    have hp₀_sa : star p₀ = p₀ := by simp [p₀]
    have hp₁_sa : star p₁ = p₁ := by simp [p₁]
    have hp₀_idem : p₀ * p₀ = p₀ := by
      calc (s₀ * star s₀) * (s₀ * star s₀)
          = s₀ * (star s₀ * s₀) * star s₀ := by simp only [mul_assoc]
        _ = p₀ := by rw [hs0, mul_one]
    have hp₁_idem : p₁ * p₁ = p₁ := by
      calc (s₁ * star s₁) * (s₁ * star s₁)
          = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = p₁ := by rw [hs1, mul_one]
    have hp₀₁ : p₀ * p₁ = 0 := by
      calc (s₀ * star s₀) * (s₁ * star s₁)
          = s₀ * (star s₀ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = 0 := by rw [h01, mul_zero, zero_mul]
    have hp₁₀ : p₁ * p₀ = 0 := by
      calc (s₁ * star s₁) * (s₀ * star s₀)
          = s₁ * (star s₁ * s₀) * star s₀ := by simp only [mul_assoc]
        _ = 0 := by rw [h10, mul_zero, zero_mul]
    let q : CuntzOInfty.{u} := 1 - (p₀ + p₁)
    have hq_sa : star q = q := by simp [q, hp₀_sa, hp₁_sa]
    have hq_idem : q * q = q := by
      have hsum : (p₀ + p₁) * (p₀ + p₁) = p₀ + p₁ := by
        rw [add_mul, mul_add, mul_add, hp₀_idem, hp₀₁, hp₁₀, hp₁_idem, add_zero, zero_add]
      calc (1 - (p₀ + p₁)) * (1 - (p₀ + p₁))
          = 1 - (p₀ + p₁) - (p₀ + p₁) + (p₀ + p₁) * (p₀ + p₁) := by noncomm_ring
        _ = q := by rw [hsum]; dsimp only [q]; noncomm_ring
    have hq_nonneg : 0 ≤ q := by
      rw [show q = star q * q by rw [hq_sa, hq_idem]]
      exact star_mul_self_nonneg q
    let φ := τ.toPositiveLinearMap
    have hφ := τ.toPositiveLinearMap_isTracialState
    have hφ_nonneg : 0 ≤ φ q := φ.map_nonneg hq_nonneg
    have hφ_q : φ q = (-1 : ℂ) := by
      have hp₀_val : φ p₀ = 1 := by
        calc φ (s₀ * star s₀) = φ (star s₀ * s₀) := hφ.2 s₀ (star s₀)
          _ = 1 := by rw [hs0, hφ.1]
      have hp₁_val : φ p₁ = 1 := by
        calc φ (s₁ * star s₁) = φ (star s₁ * s₁) := hφ.2 s₁ (star s₁)
          _ = 1 := by rw [hs1, hφ.1]
      calc φ (1 - (p₀ + p₁)) = φ 1 - (φ p₀ + φ p₁) := by rw [map_sub, map_add]
        _ = -1 := by rw [hφ.1, hp₀_val, hp₁_val]; ring
    rw [hφ_q] at hφ_nonneg
    have hre := (Complex.nonneg_iff.mp hφ_nonneg).1
    norm_num at hre⟩

/-- **Joint hypothesis non-vacuity witness under standard Lean axioms**: the hypotheses of the
Pasnicu–Rørdam $\mathcal{O}_2$- and $\mathcal{O}_\infty$-stabilization criteria are jointly
inhabited on concrete separable $C^*$-algebras (`ℂ × ℂ` and `C(unitInterval, ℂ)`) and both the
concrete shift model `CuntzO2.{u}` and the universal Cuntz algebra
`PaperLib.CuntzKrieger.CuntzAlgebra.{u} 2` (as well as `CuntzOInfty.{u}`). -/
theorem pasnicu_rordam_tensor_hypotheses_nonvacuous.{u} :
    SeparableSpace (ULift.{u} (ℂ × ℂ)) ∧
    SeparableSpace (ULift.{u} C(unitInterval, ℂ)) ∧
    Nonempty (CuntzO2.{u} ≃⋆ₐ[ℂ] CuntzO2.{u}) ∧
    Nonempty (PaperLib.CuntzKrieger.CuntzAlgebra.{u} 2 ≃⋆ₐ[ℂ] CuntzO2.{u}) ∧
    Nonempty (CuntzOInfty.{u} ≃⋆ₐ[ℂ] CuntzOInfty.{u}) ∧
    PaperLib.IsSpatialCStarTensorProduct (ULift.{u} (ℂ × ℂ)) CuntzO2.{u}
      (SpatialTensorProduct (ULift.{u} (ℂ × ℂ)) CuntzO2.{u})
      (SpatialTensorProduct.tmul (ULift.{u} (ℂ × ℂ)) CuntzO2.{u}) ∧
    PaperLib.IsSpatialCStarTensorProduct (ULift.{u} (ℂ × ℂ)) CuntzOInfty.{u}
      (SpatialTensorProduct (ULift.{u} (ℂ × ℂ)) CuntzOInfty.{u})
      (SpatialTensorProduct.tmul (ULift.{u} (ℂ × ℂ)) CuntzOInfty.{u}) := by
  have hsep1 : SeparableSpace (ULift.{u} (ℂ × ℂ)) :=
    (ULift.up_surjective).denseRange.separableSpace
      (Isometry.continuous (f := (ULift.up : ℂ × ℂ → ULift.{u} (ℂ × ℂ))) fun _ _ ↦ rfl)
  have hsep2 : SeparableSpace (ULift.{u} C(unitInterval, ℂ)) :=
    (ULift.up_surjective).denseRange.separableSpace
      (Isometry.continuous
        (f := (ULift.up : C(unitInterval, ℂ) → ULift.{u} C(unitInterval, ℂ))) fun _ _ ↦ rfl)
  exact ⟨hsep1, hsep2,
    ⟨StarAlgEquiv.refl ℂ CuntzO2.{u}⟩,
    ⟨cuntzAlgebraTwoEquivCuntzO2.{u}⟩,
    ⟨StarAlgEquiv.refl ℂ CuntzOInfty.{u}⟩,
    isSpatialCStarTensorProduct_spatialTensorProduct (ULift.{u} (ℂ × ℂ)) CuntzO2.{u},
    isSpatialCStarTensorProduct_spatialTensorProduct (ULift.{u} (ℂ × ℂ)) CuntzOInfty.{u}⟩

end StandardAxiomsWitnesses

end CStarAlgebra
