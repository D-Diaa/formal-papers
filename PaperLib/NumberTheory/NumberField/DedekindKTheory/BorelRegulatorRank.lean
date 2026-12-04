module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Borel Regulator Ranks, Archimedean Tensor Splitting, and Exterior Algebra Grading

For an algebraic number field $F$ with $r_1$ real places and $r_2$ pairs of complex conjugate
places ($r_1 + 2 r_2 = [F : \mathbb{Q}]$), this module proves two bridges under standard Lean
axioms:
1. **Real Archimedean Signature Decomposition**: constructs $(\mathbb{R} \otimes_{\mathbb{Q}} F)
   \simeq_{\mathbb{R}} \text{mixedSpace } F$ via density in `InfiniteAdeleRing F` and deduces
   $\dim_{\mathbb{R}}(\mathbb{R} \otimes_{\mathbb{Q}} F) = r_1 + 2 r_2 = [F : \mathbb{Q}]$.
2. **Graded Exterior Algebra of Primitive Borel Classes**: constructs `BorelPrimitiveSpace F m`
   (real places iff $5 \le m, m \equiv 1 \pmod 4$; complex places iff $3 \le m, m \equiv 1
   \pmod 2$), equips `ExteriorAlgebra ℝ` up to degree $N$ with `ExteriorAlgebra.gradedAlgebra`
   and total cohomological degree grading `borelCohomGradedAlgebra`, and proves primitive and
   low-degree exterior dimensions.

## Main definitions

- `PaperLib.NumberTheory.NumberField.DedekindKTheory.realTensorMixedSpaceAlgEquiv`
- `PaperLib.NumberTheory.NumberField.DedekindKTheory.BorelPrimitiveIndex`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.BorelPrimitiveSpace`
- `PaperLib.NumberTheory.NumberField.DedekindKTheory.BorelRealPrimitiveSpace`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.BorelComplexPrimitiveSpace`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.BorelTotalPrimitiveSpace`
- `PaperLib.NumberTheory.NumberField.DedekindKTheory.borelCohomSubmodule`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.borelCohomGradedAlgebra`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.borelCohomAlgEquiv`

## Main results

- `PaperLib.NumberTheory.NumberField.DedekindKTheory.finrank_realTensor_places`
- `PaperLib.NumberTheory.NumberField.DedekindKTheory.finrank_borelPrimitiveSpace_four_mul_add_five`
- `PaperLib.NumberTheory.NumberField.DedekindKTheory.finrank_exteriorAlgebra_borelReal`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.finrank_exteriorAlgebra_borelComplex`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.finrank_borelCohom_three_five_six_eight`

## References

- A. Borel, *Stable real cohomology of arithmetic groups*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 235–272.
- C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. 55 (1979), 251–295.
- W. G. Dwyer and E. M. Friedlander, *Algebraic and etale K-theory*, Trans. Amer. Math. Soc. 292
  (1985), 247–280.

## Tags

Borel regulator, algebraic K-theory, number field, exterior algebra, graded algebra,
étale Euler characteristic
-/

public section

open scoped DirectSum NumberField TensorProduct

namespace PaperLib.NumberTheory.NumberField.DedekindKTheory

/-! ### 1. Real Archimedean Signature Decomposition -/

section ArchimedeanDecomposition

variable (F : Type*) [Field F] [NumberField F]

private noncomputable def mixedEmbeddingAlgHom :
    F →ₐ[ℚ] NumberField.mixedEmbedding.mixedSpace F where
  toRingHom := NumberField.mixedEmbedding F
  commutes' q := by
    ext v <;> simp [NumberField.mixedEmbedding, Algebra.algebraMap_eq_smul_one]

private noncomputable def realTensorToMixedSpace :
    (ℝ ⊗[ℚ] F) →ₐ[ℝ] NumberField.mixedEmbedding.mixedSpace F :=
  Algebra.TensorProduct.lift
    (Algebra.ofId ℝ (NumberField.mixedEmbedding.mixedSpace F))
    (mixedEmbeddingAlgHom F) (fun _ _ ↦ mul_comm _ _)

/-- The mixed canonical embedding $F \hookrightarrow \mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$
has dense image in `NumberField.mixedEmbedding.mixedSpace F`. -/
theorem denseRange_mixedEmbedding : DenseRange (NumberField.mixedEmbedding F) := by
  have hcont : Continuous (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F) := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun v ↦
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
          v.2).continuous.comp (continuous_apply v.1)
    · exact continuous_pi fun v ↦
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding
          v.1).continuous.comp (continuous_apply v.1)
  have heq : (NumberField.mixedEmbedding F : F → NumberField.mixedEmbedding.mixedSpace F) =
      (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F) ∘
        (algebraMap F (NumberField.InfiniteAdeleRing F)) := by
    funext x
    rw [Function.comp_apply, NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    ext v <;> simp [NumberField.InfiniteAdeleRing.algebraMap_apply, NumberField.mixedEmbedding]
  rw [heq]
  exact DenseRange.comp (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).surjective.denseRange
    (NumberField.InfiniteAdeleRing.denseRange_algebraMap F) hcont

private lemma bijective_realTensorToMixedSpace :
    Function.Bijective (realTensorToMixedSpace F) := by
  have hdense := denseRange_mixedEmbedding F
  have hrange : Set.range (NumberField.mixedEmbedding F) ⊆
      (realTensorToMixedSpace F).toLinearMap.range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨1 ⊗ₜ[ℚ] x, ?_⟩
    simp only [AlgHom.toLinearMap_apply, realTensorToMixedSpace, Algebra.TensorProduct.lift_tmul,
      map_one, mixedEmbeddingAlgHom, AlgHom.coe_mk]
    exact one_mul _
  have hclosed : IsClosed ((realTensorToMixedSpace F).toLinearMap.range :
      Set (NumberField.mixedEmbedding.mixedSpace F)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hsurj : Function.Surjective (realTensorToMixedSpace F).toLinearMap := fun y ↦
    SetLike.mem_coe.mp (hclosed.closure_subset_iff.mpr hrange
      (by rw [hdense.closure_range]; trivial))
  have hfin : Module.finrank ℝ (ℝ ⊗[ℚ] F) =
      Module.finrank ℝ (NumberField.mixedEmbedding.mixedSpace F) := by
    rw [(TensorProduct.isBaseChange ℚ F ℝ).finrank_eq, NumberField.mixedEmbedding.finrank]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- Canonical $\mathbb{R}$-algebra isomorphism $(\mathbb{R} \otimes_{\mathbb{Q}} F)
\simeq_{\mathbb{R}} \mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$. -/
noncomputable def realTensorMixedSpaceAlgEquiv :
    (ℝ ⊗[ℚ] F) ≃ₐ[ℝ] NumberField.mixedEmbedding.mixedSpace F :=
  AlgEquiv.ofBijective (realTensorToMixedSpace F) (bijective_realTensorToMixedSpace F)

/-- Evaluation of `realTensorMixedSpaceAlgEquiv F` on a pure tensor $r \otimes x$. -/
@[simp]
theorem realTensorMixedSpaceAlgEquiv_apply_tmul (r : ℝ) (x : F) :
    realTensorMixedSpaceAlgEquiv F (r ⊗ₜ[ℚ] x) = r • NumberField.mixedEmbedding F x := by
  simp only [realTensorMixedSpaceAlgEquiv, AlgEquiv.ofBijective_apply, realTensorToMixedSpace,
    Algebra.TensorProduct.lift_tmul, mixedEmbeddingAlgHom, AlgHom.coe_mk, Algebra.smul_def,
    Algebra.ofId_apply]

/-- Equality $\dim_{\mathbb{R}}(\mathbb{R} \otimes_{\mathbb{Q}} F) =
\dim_{\mathbb{R}}(\text{mixedSpace } F)$. -/
theorem finrank_realTensor_eq_mixedSpace :
    Module.finrank ℝ (ℝ ⊗[ℚ] F) =
      Module.finrank ℝ (NumberField.mixedEmbedding.mixedSpace F) :=
  (realTensorMixedSpaceAlgEquiv F).toLinearEquiv.finrank_eq

/-- Real dimension formula $\dim_{\mathbb{R}}(\text{mixedSpace } F) = r_1(F) + 2 r_2(F)$. -/
theorem finrank_mixedSpace_eq_places :
    Module.finrank ℝ (NumberField.mixedEmbedding.mixedSpace F) =
      NumberField.InfinitePlace.nrRealPlaces F +
        2 * NumberField.InfinitePlace.nrComplexPlaces F := by
  classical
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, NumberField.InfinitePlace.nrRealPlaces,
    NumberField.InfinitePlace.nrComplexPlaces, mul_comm]

/-- Archimedean signature decomposition $\dim_{\mathbb{R}}(\mathbb{R} \otimes_{\mathbb{Q}} F) =
r_1(F) + 2 r_2(F) = [F : \mathbb{Q}]$. -/
theorem finrank_realTensor_places :
    Module.finrank ℝ (ℝ ⊗[ℚ] F) =
      NumberField.InfinitePlace.nrRealPlaces F +
        2 * NumberField.InfinitePlace.nrComplexPlaces F ∧
    Module.finrank ℝ (ℝ ⊗[ℚ] F) = Module.finrank ℚ F :=
  ⟨by rw [finrank_realTensor_eq_mixedSpace, finrank_mixedSpace_eq_places],
   by rw [finrank_realTensor_eq_mixedSpace, NumberField.mixedEmbedding.finrank]⟩

end ArchimedeanDecomposition

/-! ### 2. Primitive Borel Generator Spaces and Dimension Theorems -/

section PrimitiveSpaces

/-- Real-place primitive Borel generator index in degree $m$ ($5 \le m, m \equiv 1 \pmod 4$). -/
@[expose] def BorelRealPrimitiveIndex (F : Type*) [Field F] (m : ℕ) : Type _ :=
  { w : NumberField.InfinitePlace F // w.IsReal ∧ 5 ≤ m ∧ m % 4 = 1 }

/-- Complex-place primitive Borel generator index in degree $m$ ($3 \le m, m \equiv 1 \pmod 2$).
-/
@[expose] def BorelComplexPrimitiveIndex (F : Type*) [Field F] (m : ℕ) : Type _ :=
  { w : NumberField.InfinitePlace F // w.IsComplex ∧ 3 ≤ m ∧ m % 2 = 1 }

/-- Total primitive Borel generator index type in cohomological degree $m$. -/
@[expose] def BorelPrimitiveIndex (F : Type*) [Field F] (m : ℕ) : Type _ :=
  BorelRealPrimitiveIndex F m ⊕ BorelComplexPrimitiveIndex F m

/-- Real vector space of primitive Borel cohomology classes in degree $m$ for $F$. -/
abbrev BorelPrimitiveSpace (F : Type*) [Field F] (m : ℕ) : Type _ :=
  BorelPrimitiveIndex F m → ℝ

/-- Fintype instance for `BorelRealPrimitiveIndex F m` when `F` is a number field. -/
noncomputable scoped instance instFintypeBorelRealPrimitiveIndex
    (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    Fintype (BorelRealPrimitiveIndex F m) := by
  classical
  change Fintype { w : NumberField.InfinitePlace F // _ }
  infer_instance

/-- Fintype instance for `BorelComplexPrimitiveIndex F m` when `F` is a number field. -/
noncomputable scoped instance instFintypeBorelComplexPrimitiveIndex
    (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    Fintype (BorelComplexPrimitiveIndex F m) := by
  classical
  change Fintype { w : NumberField.InfinitePlace F // _ }
  infer_instance

/-- Fintype instance for `BorelPrimitiveIndex F m` when `F` is a number field. -/
noncomputable scoped instance instFintypeBorelPrimitiveIndex
    (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    Fintype (BorelPrimitiveIndex F m) := by
  change Fintype (BorelRealPrimitiveIndex F m ⊕ BorelComplexPrimitiveIndex F m)
  infer_instance

/-- Decidable equality instance for `BorelPrimitiveIndex F m`. -/
noncomputable scoped instance instDecidableEqBorelPrimitiveIndex
    (F : Type*) [Field F] (m : ℕ) : DecidableEq (BorelPrimitiveIndex F m) := by
  classical
  infer_instance

private lemma card_borelRealPrimitiveIndex (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    Fintype.card (BorelRealPrimitiveIndex F m) =
      if 5 ≤ m ∧ m % 4 = 1 then NumberField.InfinitePlace.nrRealPlaces F else 0 := by
  classical
  by_cases hm : 5 ≤ m ∧ m % 4 = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    exact Fintype.card_congr
      (⟨fun x ↦ ⟨x.1, x.2.1⟩, fun x ↦ ⟨x.1, x.2, hm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        BorelRealPrimitiveIndex F m ≃ { w : NumberField.InfinitePlace F // w.IsReal })
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have : IsEmpty (BorelRealPrimitiveIndex F m) := ⟨fun x ↦ hm x.2.2⟩
    exact Fintype.card_eq_zero

private lemma card_borelComplexPrimitiveIndex (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    Fintype.card (BorelComplexPrimitiveIndex F m) =
      if 3 ≤ m ∧ m % 2 = 1 then NumberField.InfinitePlace.nrComplexPlaces F else 0 := by
  classical
  by_cases hm : 3 ≤ m ∧ m % 2 = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    exact Fintype.card_congr
      (⟨fun x ↦ ⟨x.1, x.2.1⟩, fun x ↦ ⟨x.1, x.2, hm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        BorelComplexPrimitiveIndex F m ≃ { w : NumberField.InfinitePlace F // w.IsComplex })
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have : IsEmpty (BorelComplexPrimitiveIndex F m) := ⟨fun x ↦ hm x.2.2⟩
    exact Fintype.card_eq_zero

section DimensionTheorems

variable (F : Type*) [Field F] [NumberField F]

/-- Exact real dimension of `BorelPrimitiveSpace F m`. -/
theorem finrank_borelPrimitiveSpace_eq (m : ℕ) :
    Module.finrank ℝ (BorelPrimitiveSpace F m) =
      (if 5 ≤ m ∧ m % 4 = 1 then NumberField.InfinitePlace.nrRealPlaces F else 0) +
        (if 3 ≤ m ∧ m % 2 = 1 then NumberField.InfinitePlace.nrComplexPlaces F else 0) := by
  rw [Module.finrank_fintype_fun_eq_card]
  change Fintype.card (BorelRealPrimitiveIndex F m ⊕ BorelComplexPrimitiveIndex F m) = _
  rw [Fintype.card_sum, card_borelRealPrimitiveIndex, card_borelComplexPrimitiveIndex]

/-- `BorelPrimitiveSpace F m` has dimension $0$ in every even degree $m$. -/
theorem finrank_borelPrimitiveSpace_eq_zero_of_even {m : ℕ} (hm : Even m) :
    Module.finrank ℝ (BorelPrimitiveSpace F m) = 0 := by
  obtain ⟨k, rfl⟩ := hm
  rw [finrank_borelPrimitiveSpace_eq,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]

/-- `BorelPrimitiveSpace F (2 * i)` has dimension $0$ for all $i \in \mathbb{N}$. -/
@[simp]
theorem finrank_borelPrimitiveSpace_two_mul (i : ℕ) :
    Module.finrank ℝ (BorelPrimitiveSpace F (2 * i)) = 0 :=
  finrank_borelPrimitiveSpace_eq_zero_of_even F (even_two_mul i)

/-- `BorelPrimitiveSpace F m` has dimension $0$ in all low degrees $m < 3$. -/
theorem finrank_borelPrimitiveSpace_eq_zero_of_lt_three {m : ℕ} (hm : m < 3) :
    Module.finrank ℝ (BorelPrimitiveSpace F m) = 0 := by
  rw [finrank_borelPrimitiveSpace_eq,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]

/-- In degree $m = 4 k + 3$ ($i = 2 k + 2$ even), `finrank ℝ (BorelPrimitiveSpace F m) = r_2(F)`.
-/
@[simp]
theorem finrank_borelPrimitiveSpace_four_mul_add_three (k : ℕ) :
    Module.finrank ℝ (BorelPrimitiveSpace F (4 * k + 3)) =
      NumberField.InfinitePlace.nrComplexPlaces F := by
  rw [finrank_borelPrimitiveSpace_eq, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h), zero_add]

/-- In degree $m = 4 k + 5$ ($i = 2 k + 3$ odd),
`finrank ℝ (BorelPrimitiveSpace F m) = r_1(F) + r_2(F)`. -/
@[simp]
theorem finrank_borelPrimitiveSpace_four_mul_add_five (k : ℕ) :
    Module.finrank ℝ (BorelPrimitiveSpace F (4 * k + 5)) =
      NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F := by
  rw [finrank_borelPrimitiveSpace_eq,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]


end DimensionTheorems

end PrimitiveSpaces

/-! ### 3. Graded Exterior Algebra of Primitive Borel Classes -/

section GradedExteriorAlgebra

/-- Real-place primitive Borel generator index up to cohomological cutoff $N$. -/
@[expose] def BorelRealTotalIndex (F : Type*) [Field F] (N : ℕ) : Type _ :=
  (m : Fin (N + 1)) × BorelRealPrimitiveIndex F m

/-- Complex-place primitive Borel generator index up to cohomological cutoff $N$. -/
@[expose] def BorelComplexTotalIndex (F : Type*) [Field F] (N : ℕ) : Type _ :=
  (m : Fin (N + 1)) × BorelComplexPrimitiveIndex F m

/-- Combined primitive Borel generator index up to cohomological cutoff $N$. -/
@[expose] def BorelTotalPrimitiveIndex (F : Type*) [Field F] (N : ℕ) : Type _ :=
  (m : Fin (N + 1)) × BorelPrimitiveIndex F m

/-- Real-place primitive Borel generator space up to cutoff $N$
(generating $\bigwedge^*(x_5, x_9, \dots)$). -/
abbrev BorelRealPrimitiveSpace (F : Type*) [Field F] (N : ℕ) : Type _ :=
  BorelRealTotalIndex F N → ℝ

/-- Complex-place primitive Borel generator space up to cutoff $N$
(generating $\bigwedge^*(x_3, x_5, x_7, \dots)$). -/
abbrev BorelComplexPrimitiveSpace (F : Type*) [Field F] (N : ℕ) : Type _ :=
  BorelComplexTotalIndex F N → ℝ

/-- Total primitive Borel generator space up to cutoff $N$. -/
abbrev BorelTotalPrimitiveSpace (F : Type*) [Field F] (N : ℕ) : Type _ :=
  BorelTotalPrimitiveIndex F N → ℝ

/-- Fintype instance for `BorelRealTotalIndex F N` when `F` is a number field. -/
noncomputable scoped instance instFintypeBorelRealTotalIndex
    (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Fintype (BorelRealTotalIndex F N) := by
  classical
  change Fintype ((m : Fin (N + 1)) × BorelRealPrimitiveIndex F m)
  infer_instance

/-- Fintype instance for `BorelComplexTotalIndex F N` when `F` is a number field. -/
noncomputable scoped instance instFintypeBorelComplexTotalIndex
    (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Fintype (BorelComplexTotalIndex F N) := by
  classical
  change Fintype ((m : Fin (N + 1)) × BorelComplexPrimitiveIndex F m)
  infer_instance

/-- Fintype instance for `BorelTotalPrimitiveIndex F N` when `F` is a number field. -/
noncomputable scoped instance instFintypeBorelTotalPrimitiveIndex
    (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Fintype (BorelTotalPrimitiveIndex F N) := by
  classical
  change Fintype ((m : Fin (N + 1)) × BorelPrimitiveIndex F m)
  infer_instance

/-- Decidable equality instance for `BorelTotalPrimitiveIndex F N`. -/
noncomputable scoped instance instDecidableEqBorelTotalPrimitiveIndex
    (F : Type*) [Field F] (N : ℕ) : DecidableEq (BorelTotalPrimitiveIndex F N) := by
  classical
  infer_instance

/-- Canonical wedge-length grading on `ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N)`. -/
@[instance_reducible]
noncomputable def borelExteriorWedgeGradedAlgebra (F : Type*) [Field F] (N : ℕ) :
    GradedAlgebra fun k ↦ ⋀[ℝ]^k (BorelTotalPrimitiveSpace F N) :=
  ExteriorAlgebra.gradedAlgebra ℝ (BorelTotalPrimitiveSpace F N)

/-- Total cohomological degree $\sum_{x \in S} \deg(x)$ of a subset of primitive generators. -/
def borelCohomDegree {F : Type*} [Field F] {N : ℕ}
    (S : Finset (BorelTotalPrimitiveIndex F N)) : ℕ :=
  ∑ x ∈ S, (x.1 : ℕ)

private def mkTotalIdx {F : Type*} [Field F] {N : ℕ} (m : Fin (N + 1))
    (x : BorelPrimitiveIndex F m) : BorelTotalPrimitiveIndex F N := ⟨m, x⟩

private lemma mkTotalIdx_fst {F : Type*} [Field F] {N : ℕ} (m : Fin (N + 1))
    (x : BorelPrimitiveIndex F m) : ((mkTotalIdx m x).1 : ℕ) = (m : ℕ) := rfl

private lemma mkTotalIdx_inj_snd {F : Type*} [Field F] {N : ℕ} {m : Fin (N + 1)}
    {x y : BorelPrimitiveIndex F m} (h : mkTotalIdx m x = mkTotalIdx m y) : x = y :=
  eq_of_heq (Sigma.mk.inj h).2

private noncomputable def borelBasisGen {F : Type*} [Field F] {N : ℕ}
    (x : BorelTotalPrimitiveIndex F N) : ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N) :=
  ExteriorAlgebra.ι ℝ (Pi.single x (1 : ℝ))

/-- Homogeneous submodule of total cohomological degree $d$ in
`ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N)`. -/
noncomputable def borelCohomSubmodule (F : Type*) [Field F] (N d : ℕ) :
    Submodule ℝ (ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N)) :=
  Submodule.span ℝ
    { z | ∃ l : List (BorelTotalPrimitiveIndex F N),
      (l.map (fun x ↦ (x.1 : ℕ))).sum = d ∧ z = (l.map borelBasisGen).prod }

private lemma mem_borelCohomSubmodule_prod {F : Type*} [Field F] {N : ℕ}
    (l : List (BorelTotalPrimitiveIndex F N)) :
    (l.map borelBasisGen).prod ∈ borelCohomSubmodule F N (l.map (fun x ↦ (x.1 : ℕ))).sum :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

private lemma borelBasisGen_mem {F : Type*} [Field F] {N : ℕ}
    (x : BorelTotalPrimitiveIndex F N) :
    borelBasisGen x ∈ borelCohomSubmodule F N (x.1 : ℕ) := by
  simpa using mem_borelCohomSubmodule_prod [x]

private noncomputable def borelBasisGenHom {F : Type*} [Field F] {N : ℕ}
    (x : BorelTotalPrimitiveIndex F N) : ↥(borelCohomSubmodule F N (x.1 : ℕ)) :=
  ⟨borelBasisGen x, borelBasisGen_mem x⟩

scoped instance instGradedMonoidBorelCohomSubmodule (F : Type*) [Field F] (N : ℕ) :
    SetLike.GradedMonoid (borelCohomSubmodule F N) where
  one_mem := by simpa using mem_borelCohomSubmodule_prod (F := F) (N := N) []
  mul_mem {i j x y} hx hy := by
    induction hx using Submodule.span_induction generalizing j y with
    | mem z hz =>
      rcases hz with ⟨l₁, rfl, rfl⟩
      induction hy using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨l₂, rfl, rfl⟩
        simpa [List.map_append, List.sum_append, List.prod_append] using
          mem_borelCohomSubmodule_prod (F := F) (N := N) (l₁ ++ l₂)
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ (ha hy) (hb hy)
    | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r (ha hy)

private lemma directSum_of_add_of_eq_zero {F : Type*} [Field F] {N d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {x : ↥(borelCohomSubmodule F N d₁)} {y : ↥(borelCohomSubmodule F N d₂)}
    (hxy : (x : ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N)) + y = 0) :
    DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) d₁ x +
      DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) d₂ y = 0 := by
  subst hd; rw [← map_add]
  convert map_zero (DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) d₁)
  exact Subtype.ext hxy

private noncomputable def borelCohomLiftMap (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    BorelTotalPrimitiveSpace F N →ₗ[ℝ]
      DirectSum ℕ (fun d ↦ ↥(borelCohomSubmodule F N d)) where
  toFun v := ∑ x : BorelTotalPrimitiveIndex F N,
    v x • DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) (x.1 : ℕ) (borelBasisGenHom x)
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma borelCohomLiftMap_sq_zero (F : Type*) [Field F] [NumberField F] (N : ℕ)
    (v : BorelTotalPrimitiveSpace F N) :
    borelCohomLiftMap F N v * borelCohomLiftMap F N v = 0 := by
  let f : BorelTotalPrimitiveIndex F N → BorelTotalPrimitiveIndex F N →
      DirectSum ℕ (fun d ↦ ↥(borelCohomSubmodule F N d)) :=
    fun x y ↦ (v x * v y) •
      (DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) (x.1 : ℕ) (borelBasisGenHom x) *
       DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) (y.1 : ℕ) (borelBasisGenHom y))
  have hexpr : borelCohomLiftMap F N v * borelCohomLiftMap F N v = ∑ x, ∑ y, f x y := by
    simp only [borelCohomLiftMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [smul_mul_smul_comm]
  have hpair : ∀ x y, f x y + f y x = 0 := fun x y ↦ by
    dsimp only [f]; rw [mul_comm (v y) (v x), ← smul_add]
    have h0 :
        DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) (x.1 : ℕ) (borelBasisGenHom x) *
          DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) (y.1 : ℕ) (borelBasisGenHom y) +
        DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) (y.1 : ℕ) (borelBasisGenHom y) *
          DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) (x.1 : ℕ) (borelBasisGenHom x) =
          0 := by
      rw [DirectSum.of_mul_of, DirectSum.of_mul_of]
      refine directSum_of_add_of_eq_zero (add_comm (x.1 : ℕ) (y.1 : ℕ)) ?_
      exact ExteriorAlgebra.ι_add_mul_swap _ _
    rw [h0, smul_zero]
  have htwo : (2 : ℝ) • (borelCohomLiftMap F N v * borelCohomLiftMap F N v) = 0 := by
    rw [two_smul, hexpr]
    calc (∑ x, ∑ y, f x y) + ∑ x, ∑ y, f x y
        = (∑ x, ∑ y, f x y) + ∑ x, ∑ y, f y x := by congr 1; exact Finset.sum_comm
      _ = ∑ x, ∑ y, (f x y + f y x) := by simp only [← Finset.sum_add_distrib]
      _ = 0 := by simp [hpair]
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private noncomputable def borelCohomDecompose (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N) →ₐ[ℝ]
      DirectSum ℕ (fun d ↦ ↥(borelCohomSubmodule F N d)) :=
  ExteriorAlgebra.lift ℝ ⟨borelCohomLiftMap F N, borelCohomLiftMap_sq_zero F N⟩

private lemma borelCohomDecompose_gen {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (x : BorelTotalPrimitiveIndex F N) :
    borelCohomDecompose F N (borelBasisGen x) =
      DirectSum.of (fun d ↦ ↥(borelCohomSubmodule F N d)) (x.1 : ℕ) (borelBasisGenHom x) := by
  simp only [borelCohomDecompose, borelBasisGen, ExteriorAlgebra.lift_ι_apply, borelCohomLiftMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [Pi.single_eq_of_ne hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Total cohomological degree grading `GradedAlgebra (borelCohomSubmodule F N)` on
`ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N)`. -/
@[instance_reducible]
noncomputable def borelCohomGradedAlgebra (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    GradedAlgebra (borelCohomSubmodule F N) := by
  refine GradedAlgebra.ofAlgHom (borelCohomSubmodule F N) (borelCohomDecompose F N) ?_ ?_
  · apply ExteriorAlgebra.hom_ext; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.coe_comp,
      Function.comp_apply, AlgHom.coe_id, id_eq, borelCohomDecompose,
      ExteriorAlgebra.lift_ι_apply, borelCohomLiftMap, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, DirectSum.coeAlgHom_of]
    have hv : v = ∑ x : BorelTotalPrimitiveIndex F N, v x • Pi.single x (1 : ℝ) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, borelBasisGen, borelBasisGenHom]
  · intro d ⟨z, hz⟩
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨l, rfl, rfl⟩; clear z
      induction l with
      | nil => change borelCohomDecompose F N 1 = DirectSum.of _ 0 1; rw [map_one]; rfl
      | cons a l ih =>
        change borelCohomDecompose F N (borelBasisGen a * (l.map borelBasisGen).prod) =
          DirectSum.of (fun i ↦ ↥(borelCohomSubmodule F N i))
            ((a.1 : ℕ) + (l.map (fun x ↦ (x.1 : ℕ))).sum)
            ⟨borelBasisGen a * (l.map borelBasisGen).prod, _⟩
        rw [map_mul, borelCohomDecompose_gen, ih, DirectSum.of_mul_of]; rfl
    | zero => change borelCohomDecompose F N 0 = DirectSum.of _ d 0; rw [map_zero, map_zero]
    | add a b ha hb iha ihb =>
      change borelCohomDecompose F N (a + b) =
        DirectSum.of (fun i ↦ ↥(borelCohomSubmodule F N i)) d (⟨a, ha⟩ + ⟨b, hb⟩)
      rw [map_add, iha, ihb, map_add]
    | smul r a ha iha =>
      change borelCohomDecompose F N (r • a) =
        DirectSum.of (fun i ↦ ↥(borelCohomSubmodule F N i)) d (r • ⟨a, ha⟩)
      rw [map_smul, iha]
      exact ((DirectSum.lof ℝ ℕ (fun i ↦ ↥(borelCohomSubmodule F N i)) d).map_smul
        r ⟨a, ha⟩).symm

/-- Canonical graded $\mathbb{R}$-algebra equivalence
`ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N) ≃ₐ[ℝ] ⨁ d, borelCohomSubmodule F N d`. -/
noncomputable def borelCohomAlgEquiv (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N) ≃ₐ[ℝ]
      DirectSum ℕ (fun d ↦ ↥(borelCohomSubmodule F N d)) :=
  let _ : GradedAlgebra (borelCohomSubmodule F N) := borelCohomGradedAlgebra F N
  DirectSum.decomposeAlgEquiv (borelCohomSubmodule F N)

private lemma basis_mem_borelCohomSubmodule {F : Type*} [Field F] [NumberField F] {N : ℕ}
    [LinearOrder (BorelTotalPrimitiveIndex F N)] (S : Finset (BorelTotalPrimitiveIndex F N)) :
    (Pi.basisFun ℝ (BorelTotalPrimitiveIndex F N)).ExteriorAlgebra S ∈
      borelCohomSubmodule F N (borelCohomDegree S) := by
  have heq : (Pi.basisFun ℝ (BorelTotalPrimitiveIndex F N)).ExteriorAlgebra S =
      ((List.ofFn (S.orderEmbOfFin rfl)).map borelBasisGen).prod := by
    simp [Module.Basis.ExteriorAlgebra, Module.Basis.exteriorPower,
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
      Set.powersetCard.ofFinEmbEquiv, List.map_ofFn, Function.comp_def, borelBasisGen]; rfl
  rw [heq]
  have hsum : (List.map (fun x : BorelTotalPrimitiveIndex F N ↦ (x.1 : ℕ))
      (List.ofFn (S.orderEmbOfFin rfl))).sum = borelCohomDegree S := by
    rw [List.map_ofFn, List.sum_ofFn]; dsimp only [Function.comp_apply]
    have hinj : Function.Injective (S.orderEmbOfFin rfl) := (S.orderEmbOfFin rfl).injective
    rw [← Finset.sum_image (f := fun x : BorelTotalPrimitiveIndex F N ↦ (x.1 : ℕ))
      (fun x _ y _ h ↦ hinj h)]
    congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp (Finset.range_orderEmbOfFin S rfl) x
  rw [← hsum]; exact mem_borelCohomSubmodule_prod _

/-- Exact dimension formula for `borelCohomSubmodule F N d`. -/
theorem finrank_borelCohomSubmodule_eq_card (F : Type*) [Field F] [NumberField F] (N d : ℕ) :
    Module.finrank ℝ ↥(borelCohomSubmodule F N d) =
      Fintype.card { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = d } := by
  classical
  let eFin := Fintype.equivFin (BorelTotalPrimitiveIndex F N)
  let _ : LinearOrder (BorelTotalPrimitiveIndex F N) := LinearOrder.lift' eFin eFin.injective
  let bEA := (Pi.basisFun ℝ (BorelTotalPrimitiveIndex F N)).ExteriorAlgebra
  let v : { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = d } →
      ↥(borelCohomSubmodule F N d) :=
    fun S ↦ ⟨bEA S.1, Eq.mpr (congrArg (fun d' ↦ bEA S.1 ∈ borelCohomSubmodule F N d') S.2.symm)
      (basis_mem_borelCohomSubmodule S.1)⟩
  let bPiece : Module.Basis { S : Finset (BorelTotalPrimitiveIndex F N) //
      borelCohomDegree S = d } ℝ ↥(borelCohomSubmodule F N d) := by
    refine Module.Basis.mk (v := v) ?_ ?_
    · exact (LinearMap.linearIndependent_iff (borelCohomSubmodule F N d).subtype
        (Submodule.ker_subtype _)).mp (bEA.linearIndependent.comp _ Subtype.val_injective)
    · intro ⟨z, hz⟩ _
      let _ : GradedAlgebra (borelCohomSubmodule F N) := borelCohomGradedAlgebra F N
      have hindep : iSupIndep (borelCohomSubmodule F N) :=
        DirectSum.IsInternal.submodule_iSupIndep
          (DirectSum.Decomposition.isInternal (borelCohomSubmodule F N))
      let S₁ := Finset.univ.filter
        (fun S : Finset (BorelTotalPrimitiveIndex F N) ↦ borelCohomDegree S = d)
      let y₁ := ∑ S ∈ S₁, bEA.repr z S • bEA S
      let y₂ := ∑ S ∈ Finset.univ.filter
        (fun S : Finset (BorelTotalPrimitiveIndex F N) ↦ borelCohomDegree S ≠ d),
        bEA.repr z S • bEA S
      have hsplit : z = y₁ + y₂ := by
        have hs := (bEA.sum_repr z).symm
        rw [hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun S : Finset (BorelTotalPrimitiveIndex F N) ↦ borelCohomDegree S = d)]
      have hy1 : y₁ ∈ borelCohomSubmodule F N d := by
        refine Submodule.sum_mem _ fun S hS ↦ ?_; rw [Finset.mem_filter] at hS
        exact Submodule.smul_mem _ _
          (Eq.mpr (congrArg (fun d' ↦ bEA S ∈ borelCohomSubmodule F N d') hS.2.symm)
            (basis_mem_borelCohomSubmodule S))
      have hy2_zero : y₂ = 0 := by
        have hy2_d : y₂ ∈ borelCohomSubmodule F N d := by
          rw [show y₂ = z - y₁ from by rw [hsplit]; abel]; exact Submodule.sub_mem _ hz hy1
        have hy2_ne : y₂ ∈ ⨆ d' ∈ { d' : ℕ | d' ≠ d }, borelCohomSubmodule F N d' := by
          refine Submodule.sum_mem _ fun S hS ↦ ?_; rw [Finset.mem_filter] at hS
          exact Submodule.mem_iSup_of_mem (borelCohomDegree S)
            (Submodule.mem_iSup_of_mem hS.2
              (Submodule.smul_mem _ _ (basis_mem_borelCohomSubmodule S)))
        exact (Submodule.disjoint_def.mp (hindep.disjoint_biSup (by simp))) y₂ hy2_d hy2_ne
      have hz_eq : z = y₁ := by rw [hsplit, hy2_zero, add_zero]
      have hval : (⟨z, hz⟩ : ↥(borelCohomSubmodule F N d)) =
          ∑ S : { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = d },
            bEA.repr z S.1 • v S := by
        apply Subtype.ext; rw [Submodule.coe_sum]
        change z = ∑ S : { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = d },
          ↑(bEA.repr z S.1 • v S)
        conv_lhs => rw [hz_eq]
        change ∑ S ∈ S₁, bEA.repr z S • bEA S = _
        simp only [SetLike.val_smul, v]
        rw [← Finset.sum_subtype S₁ (fun _ ↦ by simp [S₁]) (fun S ↦ bEA.repr z S • bEA S)]
      rw [hval]
      exact Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
  exact Module.finrank_eq_card_basis bPiece

section LowDegreeExteriorDimensions

variable (F : Type*) [Field F] [NumberField F]

private lemma finrank_exteriorAlgebra_fun_eq_two_pow {I : Type*} [Finite I] :
    Module.finrank ℝ (ExteriorAlgebra ℝ (I → ℝ)) = 2 ^ Module.finrank ℝ (I → ℝ) := by
  classical
  let _ := Fintype.ofFinite I
  let eFin := Fintype.equivFin I
  let b := (Pi.basisFun ℝ I).reindex eFin
  rw [Module.finrank_eq_card_basis b.ExteriorAlgebra, Fintype.card_finset,
    Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card (R := ℝ)]

private lemma card_realDegrees (N : ℕ) :
    Fintype.card { m : Fin (N + 1) // 5 ≤ (m : ℕ) ∧ (m : ℕ) % 4 = 1 } =
      if N < 5 then 0 else (N - 1) / 4 := by
  classical
  by_cases hN : N < 5
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hN h)]
    have : IsEmpty { m : Fin (N + 1) // 5 ≤ (m : ℕ) ∧ (m : ℕ) % 4 = 1 } :=
      ⟨fun m ↦ by have := m.1.isLt; omega⟩
    exact Fintype.card_eq_zero
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hN)]
    let e : { m : Fin (N + 1) // 5 ≤ (m : ℕ) ∧ (m : ℕ) % 4 = 1 } ≃ Fin ((N - 1) / 4) :=
      ⟨fun m ↦ ⟨((m.1 : ℕ) - 5) / 4, by have := m.1.isLt; have := m.2; omega⟩,
       fun k ↦ ⟨⟨4 * k.1 + 5, by have := k.isLt; omega⟩, by dsimp; omega, by dsimp; omega⟩,
       fun m ↦ by apply Subtype.ext; apply Fin.ext; have := m.2; dsimp; omega,
       fun k ↦ by apply Fin.ext; dsimp; omega⟩
    rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_complexDegrees (N : ℕ) :
    Fintype.card { m : Fin (N + 1) // 3 ≤ (m : ℕ) ∧ (m : ℕ) % 2 = 1 } =
      if N < 3 then 0 else (N - 1) / 2 := by
  classical
  by_cases hN : N < 3
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hN h)]
    have : IsEmpty { m : Fin (N + 1) // 3 ≤ (m : ℕ) ∧ (m : ℕ) % 2 = 1 } :=
      ⟨fun m ↦ by have := m.1.isLt; omega⟩
    exact Fintype.card_eq_zero
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hN)]
    let e : { m : Fin (N + 1) // 3 ≤ (m : ℕ) ∧ (m : ℕ) % 2 = 1 } ≃ Fin ((N - 1) / 2) :=
      ⟨fun m ↦ ⟨((m.1 : ℕ) - 3) / 2, by have := m.1.isLt; have := m.2; omega⟩,
       fun k ↦ ⟨⟨2 * k.1 + 3, by have := k.isLt; omega⟩, by dsimp; omega, by dsimp; omega⟩,
       fun m ↦ by apply Subtype.ext; apply Fin.ext; have := m.2; dsimp; omega,
       fun k ↦ by apply Fin.ext; dsimp; omega⟩
    rw [Fintype.card_congr e, Fintype.card_fin]

/-- Real dimension of `BorelRealPrimitiveSpace F N` ($x_5, x_9, \dots$ up to degree $N$). -/
theorem finrank_borelRealPrimitiveSpace (N : ℕ) :
    Module.finrank ℝ (BorelRealPrimitiveSpace F N) =
      (if N < 5 then 0 else (N - 1) / 4) * NumberField.InfinitePlace.nrRealPlaces F := by
  classical
  rw [Module.finrank_fintype_fun_eq_card]
  let e : BorelRealTotalIndex F N ≃
      { m : Fin (N + 1) // 5 ≤ (m : ℕ) ∧ (m : ℕ) % 4 = 1 } ×
        { w : NumberField.InfinitePlace F // w.IsReal } :=
    ⟨fun x ↦ (⟨x.1, x.2.2.2⟩, ⟨x.2.1, x.2.2.1⟩), fun p ↦ ⟨p.1.1, p.2.1, p.2.2, p.1.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, card_realDegrees]

/-- Real dimension of $\bigwedge^k(\text{BorelRealPrimitiveSpace } F\ N)$. -/
theorem finrank_exteriorPower_borelReal (N k : ℕ) :
    Module.finrank ℝ ↥(⋀[ℝ]^k (BorelRealPrimitiveSpace F N)) =
      (Module.finrank ℝ (BorelRealPrimitiveSpace F N)).choose k := by
  rw [exteriorPower.finrank_eq]

/-- Total real dimension of $\bigwedge^*(x_5, x_9, \dots)$ up to cutoff $N$. -/
theorem finrank_exteriorAlgebra_borelReal (N : ℕ) :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelRealPrimitiveSpace F N)) =
      2 ^ Module.finrank ℝ (BorelRealPrimitiveSpace F N) :=
  finrank_exteriorAlgebra_fun_eq_two_pow

/-- Low-degree real-place exterior algebra dimensions for $N = 4, 5, 9$ ($\bigwedge^*(x_5, x_9)$).
-/
theorem finrank_exteriorAlgebra_borelReal_low (k : ℕ) :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelRealPrimitiveSpace F 4)) = 1 ∧
      Module.finrank ℝ (ExteriorAlgebra ℝ (BorelRealPrimitiveSpace F 5)) =
        2 ^ NumberField.InfinitePlace.nrRealPlaces F ∧
      Module.finrank ℝ (ExteriorAlgebra ℝ (BorelRealPrimitiveSpace F 9)) =
        2 ^ (2 * NumberField.InfinitePlace.nrRealPlaces F) ∧
      Module.finrank ℝ ↥(⋀[ℝ]^k (BorelRealPrimitiveSpace F 5)) =
        (NumberField.InfinitePlace.nrRealPlaces F).choose k := by
  have h4 : Module.finrank ℝ (BorelRealPrimitiveSpace F 4) = 0 := by
    rw [finrank_borelRealPrimitiveSpace, ite_eq_left_iff.mpr (by decide), zero_mul]
  have h5 : Module.finrank ℝ (BorelRealPrimitiveSpace F 5) =
      NumberField.InfinitePlace.nrRealPlaces F := by
    rw [finrank_borelRealPrimitiveSpace, ite_eq_right_iff.mpr (by decide)]; norm_num
  have h9 : Module.finrank ℝ (BorelRealPrimitiveSpace F 9) =
      2 * NumberField.InfinitePlace.nrRealPlaces F := by
    rw [finrank_borelRealPrimitiveSpace, ite_eq_right_iff.mpr (by decide)]
  exact ⟨by rw [finrank_exteriorAlgebra_borelReal, h4, pow_zero],
    by rw [finrank_exteriorAlgebra_borelReal, h5],
    by rw [finrank_exteriorAlgebra_borelReal, h9],
    by rw [finrank_exteriorPower_borelReal, h5]⟩

/-- Real dimension of `BorelComplexPrimitiveSpace F N` ($x_3, x_5, x_7, \dots$ up to degree $N$).
-/
theorem finrank_borelComplexPrimitiveSpace (N : ℕ) :
    Module.finrank ℝ (BorelComplexPrimitiveSpace F N) =
      (if N < 3 then 0 else (N - 1) / 2) * NumberField.InfinitePlace.nrComplexPlaces F := by
  classical
  rw [Module.finrank_fintype_fun_eq_card]
  let e : BorelComplexTotalIndex F N ≃
      { m : Fin (N + 1) // 3 ≤ (m : ℕ) ∧ (m : ℕ) % 2 = 1 } ×
        { w : NumberField.InfinitePlace F // w.IsComplex } :=
    ⟨fun x ↦ (⟨x.1, x.2.2.2⟩, ⟨x.2.1, x.2.2.1⟩), fun p ↦ ⟨p.1.1, p.2.1, p.2.2, p.1.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, card_complexDegrees]

/-- Real dimension of $\bigwedge^k(\text{BorelComplexPrimitiveSpace } F\ N)$. -/
theorem finrank_exteriorPower_borelComplex (N k : ℕ) :
    Module.finrank ℝ ↥(⋀[ℝ]^k (BorelComplexPrimitiveSpace F N)) =
      (Module.finrank ℝ (BorelComplexPrimitiveSpace F N)).choose k := by
  rw [exteriorPower.finrank_eq]

/-- Total real dimension of $\bigwedge^*(x_3, x_5, x_7, \dots)$ up to cutoff $N$. -/
theorem finrank_exteriorAlgebra_borelComplex (N : ℕ) :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelComplexPrimitiveSpace F N)) =
      2 ^ Module.finrank ℝ (BorelComplexPrimitiveSpace F N) :=
  finrank_exteriorAlgebra_fun_eq_two_pow

/-- Low-degree complex-place exterior algebra dimensions for $N = 2, 3, 5, 7$
($\bigwedge^*(x_3, x_5, x_7)$). -/
theorem finrank_exteriorAlgebra_borelComplex_low (k : ℕ) :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelComplexPrimitiveSpace F 2)) = 1 ∧
      Module.finrank ℝ (ExteriorAlgebra ℝ (BorelComplexPrimitiveSpace F 3)) =
        2 ^ NumberField.InfinitePlace.nrComplexPlaces F ∧
      Module.finrank ℝ (ExteriorAlgebra ℝ (BorelComplexPrimitiveSpace F 5)) =
        2 ^ (2 * NumberField.InfinitePlace.nrComplexPlaces F) ∧
      Module.finrank ℝ (ExteriorAlgebra ℝ (BorelComplexPrimitiveSpace F 7)) =
        2 ^ (3 * NumberField.InfinitePlace.nrComplexPlaces F) ∧
      Module.finrank ℝ ↥(⋀[ℝ]^k (BorelComplexPrimitiveSpace F 3)) =
        (NumberField.InfinitePlace.nrComplexPlaces F).choose k := by
  have h2 : Module.finrank ℝ (BorelComplexPrimitiveSpace F 2) = 0 := by
    rw [finrank_borelComplexPrimitiveSpace, ite_eq_left_iff.mpr (by decide), zero_mul]
  have h3 : Module.finrank ℝ (BorelComplexPrimitiveSpace F 3) =
      NumberField.InfinitePlace.nrComplexPlaces F := by
    rw [finrank_borelComplexPrimitiveSpace, ite_eq_right_iff.mpr (by decide)]; norm_num
  have h5 : Module.finrank ℝ (BorelComplexPrimitiveSpace F 5) =
      2 * NumberField.InfinitePlace.nrComplexPlaces F := by
    rw [finrank_borelComplexPrimitiveSpace, ite_eq_right_iff.mpr (by decide)]
  have h7 : Module.finrank ℝ (BorelComplexPrimitiveSpace F 7) =
      3 * NumberField.InfinitePlace.nrComplexPlaces F := by
    rw [finrank_borelComplexPrimitiveSpace, ite_eq_right_iff.mpr (by decide)]
  exact ⟨by rw [finrank_exteriorAlgebra_borelComplex, h2, pow_zero],
    by rw [finrank_exteriorAlgebra_borelComplex, h3],
    by rw [finrank_exteriorAlgebra_borelComplex, h5],
    by rw [finrank_exteriorAlgebra_borelComplex, h7],
    by rw [finrank_exteriorPower_borelComplex, h3]⟩

/-- Splitting of `Module.finrank ℝ (BorelTotalPrimitiveSpace F N)` into real and complex
primitive dimensions. -/
theorem finrank_borelTotalPrimitiveSpace (N : ℕ) :
    Module.finrank ℝ (BorelTotalPrimitiveSpace F N) =
      Module.finrank ℝ (BorelRealPrimitiveSpace F N) +
        Module.finrank ℝ (BorelComplexPrimitiveSpace F N) := by
  let e : BorelTotalPrimitiveIndex F N ≃
      BorelRealTotalIndex F N ⊕ BorelComplexTotalIndex F N :=
    ⟨fun ⟨m, x⟩ ↦ match x with | .inl rx => .inl ⟨m, rx⟩ | .inr cx => .inr ⟨m, cx⟩,
     fun y ↦ match y with | .inl ⟨m, rx⟩ => ⟨m, .inl rx⟩ | .inr ⟨m, cx⟩ => ⟨m, .inr cx⟩,
     fun ⟨_, x⟩ ↦ by cases x <;> rfl, fun y ↦ by cases y <;> rfl⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr e, Fintype.card_sum,
    ← Module.finrank_fintype_fun_eq_card (R := ℝ),
    ← Module.finrank_fintype_fun_eq_card (R := ℝ)]

/-- Real dimension of $\bigwedge^k(\text{BorelTotalPrimitiveSpace } F\ N)$. -/
theorem finrank_exteriorPower_borelTotal (N k : ℕ) :
    Module.finrank ℝ ↥(⋀[ℝ]^k (BorelTotalPrimitiveSpace F N)) =
      (Module.finrank ℝ (BorelTotalPrimitiveSpace F N)).choose k := by
  rw [exteriorPower.finrank_eq]

/-- Total real dimension of `ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N)`. -/
theorem finrank_exteriorAlgebra_borelTotal (N : ℕ) :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelTotalPrimitiveSpace F N)) =
      2 ^ Module.finrank ℝ (BorelTotalPrimitiveSpace F N) :=
  finrank_exteriorAlgebra_fun_eq_two_pow

omit [NumberField F] in
private lemma deg_odd_ge_three {N : ℕ} (x : BorelTotalPrimitiveIndex F N) :
    3 ≤ (x.1 : ℕ) ∧ Odd (x.1 : ℕ) := by
  rcases x with ⟨⟨m, hm⟩, rx | cx⟩
  · have hm5 : 5 ≤ m := rx.2.2.1; have hm4 : m % 4 = 1 := rx.2.2.2
    exact ⟨by dsimp; omega, Nat.odd_iff.mpr (by dsimp; omega)⟩
  · exact ⟨cx.2.2.1, Nat.odd_iff.mpr cx.2.2.2⟩

omit [NumberField F] in
private lemma three_mul_card_le_deg {N : ℕ} (S : Finset (BorelTotalPrimitiveIndex F N)) :
    3 * S.card ≤ borelCohomDegree S := by
  have hle : ∑ _x ∈ S, 3 ≤ borelCohomDegree S :=
    Finset.sum_le_sum fun x _ ↦ (deg_odd_ge_three F x).1
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle

omit [NumberField F] in
private lemma borelCohomDegree_eq_zero_iff {N : ℕ}
    (S : Finset (BorelTotalPrimitiveIndex F N)) : borelCohomDegree S = 0 ↔ S = ∅ := by
  refine ⟨fun h ↦ Finset.card_eq_zero.mp ?_, by rintro rfl; simp [borelCohomDegree]⟩
  have h3 := three_mul_card_le_deg F S; omega

private lemma card_borelCohomDegree_impossible {N d : ℕ} (hnone : d = 1 ∨ d = 2 ∨ d = 4) :
    Fintype.card { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = d } = 0 := by
  have : IsEmpty { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = d } := by
    refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
    have h3 := three_mul_card_le_deg F S
    have hcard : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hS; simp [borelCohomDegree] at hS; omega
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have ⟨hge, hodd⟩ := deg_odd_ge_three F x
      simp only [borelCohomDegree, Finset.sum_singleton] at hS
      rcases hnone with rfl | rfl | rfl <;> [omega; omega; exact absurd (hS ▸ hodd) (by decide)]
  exact Fintype.card_eq_zero

/-- Cohomological degree-$0, 1, 2, 4$ Betti numbers of `borelCohomSubmodule F N`. -/
theorem finrank_borelCohom_zero_one_two_four (N : ℕ) :
    Module.finrank ℝ ↥(borelCohomSubmodule F N 0) = 1 ∧
      Module.finrank ℝ ↥(borelCohomSubmodule F N 1) = 0 ∧
      Module.finrank ℝ ↥(borelCohomSubmodule F N 2) = 0 ∧
      Module.finrank ℝ ↥(borelCohomSubmodule F N 4) = 0 := by
  rw [finrank_borelCohomSubmodule_eq_card, finrank_borelCohomSubmodule_eq_card,
    finrank_borelCohomSubmodule_eq_card, finrank_borelCohomSubmodule_eq_card]
  refine ⟨?_, card_borelCohomDegree_impossible F (Or.inl rfl),
    card_borelCohomDegree_impossible F (Or.inr (Or.inl rfl)),
    card_borelCohomDegree_impossible F (Or.inr (Or.inr rfl))⟩
  have : Unique { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = 0 } :=
    ⟨⟨⟨∅, by simp [borelCohomDegree]⟩⟩, fun a ↦ Subtype.ext
      ((borelCohomDegree_eq_zero_iff F a.1).mp a.2)⟩
  exact Fintype.card_unique

private lemma singleDegree_card_eq {N d : ℕ} (hdN : d ≤ N) (hd_odd : d = 3 ∨ d = 5) :
    Fintype.card { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = d } =
      Fintype.card (BorelPrimitiveIndex F d) := by
  let f : BorelPrimitiveIndex F d →
      { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = d } :=
    fun x ↦ ⟨{mkTotalIdx ⟨d, Nat.lt_succ_of_le hdN⟩ x}, by simp [borelCohomDegree, mkTotalIdx_fst]⟩
  have hinj : Function.Injective f := fun x y h ↦ mkTotalIdx_inj_snd
    (Finset.singleton_injective (congrArg Subtype.val h :
      ({mkTotalIdx ⟨d, Nat.lt_succ_of_le hdN⟩ x} : Finset (BorelTotalPrimitiveIndex F N)) = _))
  have hsurj : Function.Surjective f := fun ⟨S, hS⟩ ↦ by
    have h3 := three_mul_card_le_deg F S
    have hcard : S.card = 1 := by
      rcases eq_or_ne S.card 0 with h0 | hne
      · rw [Finset.card_eq_zero.mp h0] at hS; simp [borelCohomDegree] at hS
        rcases hd_odd with rfl | rfl <;> omega
      · rcases hd_odd with rfl | rfl <;> omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    have hxdeg : (x.1 : ℕ) = d := by simpa [borelCohomDegree] using hS
    rcases x with ⟨⟨m, hm⟩, xm⟩; dsimp only at hxdeg; subst hxdeg; exact ⟨xm, Subtype.ext rfl⟩
  exact (Fintype.card_of_bijective (f := f) ⟨hinj, hsurj⟩).symm

omit [NumberField F] in
private lemma card_eq_two_of_six_or_eight {N d : ℕ} (hd : d = 6 ∨ d = 8)
    {S : Finset (BorelTotalPrimitiveIndex F N)} (hS : borelCohomDegree S = d) : S.card = 2 := by
  have h3 := three_mul_card_le_deg F S
  have hle : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by rcases hd with rfl | rfl <;> omega
  rcases hle with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0] at hS; simp [borelCohomDegree] at hS
    rcases hd with rfl | rfl <;> omega
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hodd := (deg_odd_ge_three F x).2
    simp only [borelCohomDegree, Finset.sum_singleton] at hS
    rcases hd with rfl | rfl <;> exact absurd (hS ▸ hodd) (by decide)
  · exact h2

private lemma six_degree_card_eq {N : ℕ} (hN : 5 ≤ N) :
    Fintype.card { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = 6 } =
      (Fintype.card (BorelPrimitiveIndex F 3)).choose 2 := by
  classical
  have hmem3 : ∀ S : Finset (BorelTotalPrimitiveIndex F N), borelCohomDegree S = 6 →
      S.card = 2 ∧ ∀ x ∈ S, (x.1 : ℕ) = 3 := by
    intro S hS; have hcard := card_eq_two_of_six_or_eight F (Or.inl rfl) hS
    refine ⟨hcard, fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, hcard])
    have hs := Finset.add_sum_erase S (fun z : BorelTotalPrimitiveIndex F N ↦ (z.1 : ℕ)) hx
    rw [hy, Finset.sum_singleton] at hs
    change (x.1 : ℕ) + (y.1 : ℕ) = borelCohomDegree S at hs
    have hx3 := (deg_odd_ge_three F x).1; have hy3 := (deg_odd_ge_three F y).1; omega
  let emb3 : BorelPrimitiveIndex F 3 → BorelTotalPrimitiveIndex F N :=
    fun x ↦ mkTotalIdx ⟨3, by omega⟩ x
  have hemb3 : Function.Injective emb3 := fun _ _ h ↦ mkTotalIdx_inj_snd h
  let f : Finset.powersetCard 2 (Finset.univ : Finset (BorelPrimitiveIndex F 3)) →
      { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = 6 } :=
    fun T ↦ ⟨T.1.image emb3, by
      rw [borelCohomDegree, Finset.sum_image (f := fun z : BorelTotalPrimitiveIndex F N ↦
        (z.1 : ℕ)) (fun _ _ _ _ h ↦ hemb3 h)]
      simp [emb3, mkTotalIdx_fst, (Finset.mem_powersetCard.mp T.2).2]⟩
  have hf_inj : Function.Injective f := fun T₁ T₂ h ↦
    Subtype.ext (Finset.image_injective hemb3 (congrArg Subtype.val h))
  let cast3 : ∀ z : BorelTotalPrimitiveIndex F N, (z.1 : ℕ) = 3 → BorelPrimitiveIndex F 3 :=
    fun ⟨⟨m, hm⟩, y⟩ h ↦ by dsimp at h; subst h; exact y
  have hcast3_mem : ∀ (x₁ x₂ : BorelTotalPrimitiveIndex F N)
      (h1 : (x₁.1 : ℕ) = 3) (h2 : (x₂.1 : ℕ) = 3), cast3 x₁ h1 = cast3 x₂ h2 → x₁ = x₂ := by
    rintro ⟨⟨m₁, hm₁⟩, y₁⟩ ⟨⟨m₂, hm₂⟩, y₂⟩ h1 h2 heq
    dsimp at h1 h2; subst h1; subst h2; dsimp [cast3] at heq; rw [heq]
  have hcast3_eq : ∀ (z : BorelTotalPrimitiveIndex F N) (h : (z.1 : ℕ) = 3),
      emb3 (cast3 z h) = z := by
    rintro ⟨⟨m, hm⟩, zm⟩ h; dsimp only at h; subst h; rfl
  have hf_surj : Function.Surjective f := fun ⟨S, hS⟩ ↦ by
    obtain ⟨hcard, hx3⟩ := hmem3 S hS
    let T : Finset (BorelPrimitiveIndex F 3) := S.attach.image (fun x ↦ cast3 x.1 (hx3 x.1 x.2))
    have hTcard : T.card = 2 := by
      rw [← hcard, ← Finset.card_attach (s := S)]
      exact Finset.card_image_of_injective _ fun ⟨x₁, h1⟩ ⟨x₂, h2⟩ heq ↦
        Subtype.ext (hcast3_mem x₁ x₂ (hx3 x₁ h1) (hx3 x₂ h2) heq)
    refine ⟨⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩, Subtype.ext ?_⟩
    dsimp only [f, T]; ext z; simp only [Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    refine ⟨?_, fun hz ↦ ⟨cast3 z (hx3 z hz), ⟨z, hz, rfl⟩, hcast3_eq z (hx3 z hz)⟩⟩
    rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; rwa [hcast3_eq y (hx3 y hy)]
  rw [← Fintype.card_of_bijective (f := f) ⟨hf_inj, hf_surj⟩, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]

private lemma eight_degree_card_eq {N : ℕ} (hN : 5 ≤ N) :
    Fintype.card { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = 8 } =
      Fintype.card (BorelPrimitiveIndex F 3) * Fintype.card (BorelPrimitiveIndex F 5) := by
  let p3 (x : BorelPrimitiveIndex F 3) : BorelTotalPrimitiveIndex F N := mkTotalIdx ⟨3, by omega⟩ x
  let p5 (y : BorelPrimitiveIndex F 5) : BorelTotalPrimitiveIndex F N := mkTotalIdx ⟨5, by omega⟩ y
  have h35 : ∀ x y, p3 x ≠ p5 y := fun x y h ↦ by
    have h1 := congrArg (fun z : BorelTotalPrimitiveIndex F N ↦ (z.1 : ℕ)) h
    norm_num [p3, p5, mkTotalIdx_fst] at h1
  let g : BorelPrimitiveIndex F 3 × BorelPrimitiveIndex F 5 →
      { S : Finset (BorelTotalPrimitiveIndex F N) // borelCohomDegree S = 8 } :=
    fun p ↦ ⟨{p3 p.1, p5 p.2}, by rw [borelCohomDegree, Finset.sum_pair (h35 p.1 p.2)]; rfl⟩
  have hg_inj : Function.Injective g := fun q₁ q₂ hq ↦ by
    have hval := congrArg Subtype.val hq; dsimp only [g] at hval
    have hm1 : p3 q₁.1 ∈ ({p3 q₂.1, p5 q₂.2} : Finset (BorelTotalPrimitiveIndex F N)) := by
      rw [← hval]; simp
    have hm2 : p5 q₁.2 ∈ ({p3 q₂.1, p5 q₂.2} : Finset (BorelTotalPrimitiveIndex F N)) := by
      rw [← hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1
    · rcases hm2 with h2 | h2
      · exact absurd h2.symm (h35 q₂.1 q₁.2)
      · exact Prod.ext (mkTotalIdx_inj_snd h1) (mkTotalIdx_inj_snd h2)
    · exact absurd h1 (h35 q₁.1 q₂.2)
  have hg_surj : Function.Surjective g := fun ⟨S, hS⟩ ↦ by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (card_eq_two_of_six_or_eight F (Or.inr rfl) hS)
    have hsum : (a.1 : ℕ) + (b.1 : ℕ) = 8 := by
      have hs := hS; rw [borelCohomDegree, Finset.sum_pair hab] at hs; exact hs
    obtain ⟨ka, hka⟩ := (deg_odd_ge_three F a).2; obtain ⟨kb, hkb⟩ := (deg_odd_ge_three F b).2
    have ha3 := (deg_odd_ge_three F a).1; have hb3 := (deg_odd_ge_three F b).1
    rcases a with ⟨⟨ma, hma⟩, xa⟩; rcases b with ⟨⟨mb, hmb⟩, xb⟩
    dsimp only at hsum hka hkb ha3 hb3
    rcases (by omega : (ma = 3 ∧ mb = 5) ∨ (ma = 5 ∧ mb = 3)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(xa, xb), Subtype.ext rfl⟩
    · exact ⟨(xb, xa), Subtype.ext (Finset.pair_comm (mkTotalIdx ⟨3, hmb⟩ xb)
        (mkTotalIdx ⟨5, hma⟩ xa))⟩
  rw [← Fintype.card_of_bijective (f := g) ⟨hg_inj, hg_surj⟩, Fintype.card_prod]

/-- Low-degree cohomological dimensions $b_3 = r_2$, $b_5 = r_1 + r_2$, $b_6 = \binom{r_2}{2}$,
and $b_8 = r_2(r_1 + r_2)$ for $N \ge 5$. -/
theorem finrank_borelCohom_three_five_six_eight {N : ℕ} (hN : 5 ≤ N) :
    Module.finrank ℝ ↥(borelCohomSubmodule F N 3) = NumberField.InfinitePlace.nrComplexPlaces F ∧
      Module.finrank ℝ ↥(borelCohomSubmodule F N 5) =
        NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F ∧
      Module.finrank ℝ ↥(borelCohomSubmodule F N 6) =
        (NumberField.InfinitePlace.nrComplexPlaces F).choose 2 ∧
      Module.finrank ℝ ↥(borelCohomSubmodule F N 8) =
        NumberField.InfinitePlace.nrComplexPlaces F *
          (NumberField.InfinitePlace.nrRealPlaces F +
            NumberField.InfinitePlace.nrComplexPlaces F) := by
  have hcard3 : Fintype.card (BorelPrimitiveIndex F 3) =
      NumberField.InfinitePlace.nrComplexPlaces F := by
    rw [← Module.finrank_fintype_fun_eq_card (R := ℝ), finrank_borelPrimitiveSpace_eq]; simp
  have hcard5 : Fintype.card (BorelPrimitiveIndex F 5) =
      NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F := by
    rw [← Module.finrank_fintype_fun_eq_card (R := ℝ), finrank_borelPrimitiveSpace_eq]; simp
  exact ⟨by rw [finrank_borelCohomSubmodule_eq_card,
      singleDegree_card_eq F (by omega) (Or.inl rfl), hcard3],
    by rw [finrank_borelCohomSubmodule_eq_card,
      singleDegree_card_eq F (by omega) (Or.inr rfl), hcard5],
    by rw [finrank_borelCohomSubmodule_eq_card, six_degree_card_eq F hN, hcard3],
    by rw [finrank_borelCohomSubmodule_eq_card, eight_degree_card_eq F hN, hcard3, hcard5]⟩


end LowDegreeExteriorDimensions

end GradedExteriorAlgebra

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness over $\mathbb{Q}$. -/
example :
    Module.finrank ℝ (ℝ ⊗[ℚ] ℚ) = 1 ∧
      Module.finrank ℝ (BorelPrimitiveSpace ℚ 3) = 0 ∧
      Module.finrank ℝ (BorelPrimitiveSpace ℚ 5) = 1 ∧
      Module.finrank ℝ (ExteriorAlgebra ℝ (BorelRealPrimitiveSpace ℚ 5)) = 2 ∧
      Module.finrank ℝ (ExteriorAlgebra ℝ (BorelRealPrimitiveSpace ℚ 9)) = 4 := by
  have hdeg : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hcplx : NumberField.InfinitePlace.nrComplexPlaces ℚ = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero ℚ
  have hreal : NumberField.InfinitePlace.nrRealPlaces ℚ = 1 :=
    NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hdeg
  have hlow := finrank_exteriorAlgebra_borelReal_low ℚ 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(finrank_realTensor_places ℚ).2, hdeg]
  · rw [finrank_borelPrimitiveSpace_four_mul_add_three ℚ 0, hcplx]
  · rw [finrank_borelPrimitiveSpace_four_mul_add_five ℚ 0, hreal, hcplx]
  · rw [hlow.2.1, hreal, pow_one]
  · rw [hlow.2.2.1, hreal]; norm_num

end Witnesses

end PaperLib.NumberTheory.NumberField.DedekindKTheory
