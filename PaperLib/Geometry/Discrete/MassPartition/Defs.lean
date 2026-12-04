module

public import PaperLib.AlgebraicTopology.CharacteristicClass.DualStiefelWhitney
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Mass Partitions by Euclidean Hyperplanes and Musin Partition Polynomials

Foundational geometric, measure-theoretic, and algebraic infrastructure for simultaneous mass
equipartitions in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) by families of affine hyperplanes and
mutually orthogonal affine hyperplanes, together with Musin's partition polynomials over
$\mathbb{F}_2$:

1. **Euclidean affine hyperplanes and orthogonality (`AffineSubspace`, `EuclideanSpace`)**:
   codimension-one affine hyperplanes `AffineSubspace.IsEuclideanHyperplane`, unit-normal
   hyperplanes `EuclideanSpace.hyperplaneOfNormal` and their existence and sign-uniqueness, pairwise
   orthogonal hyperplanes `AffineSubspace.AreOrthogonalHyperplanes`, and mutually orthogonal
   families `AffineSubspace.IsOrthogonalHyperplaneFamily` with orthonormal normal characterizations
   and dimension bound $k \le d$.
2. **Open orthants, hyperplane-null measures, and equipartition dimensions (`EuclideanSpace`,
   `MeasureTheory`)**: open orthants `EuclideanSpace.openOrthant`, hyperplane-null measures
   `MeasureTheory.IsHyperplaneNull` (including Lebesgue `volume` and absolutely continuous
   measures), normal-form, affine-hyperplane, and orthogonal $(k, n)$-equipartitions
   (`MeasureTheory.IsNormalEquipartition`, `MeasureTheory.IsHyperplaneEquipartition`,
   `MeasureTheory.IsOrthogonalEquipartition`), universal existence predicates
   (`MeasureTheory.AdmitsEquipartition`, `MeasureTheory.AdmitsOrthogonalEquipartition`), and
   minimal dimension functions (`MeasureTheory.equipartitionDim`,
   `MeasureTheory.orthEquipartitionDim`).
3. **Combinatorial counts and Musin partition polynomials (`MeasureTheory`, `MvPolynomial`)**:
   independent condition count `MeasureTheory.equipartitionCondCount`, geometric dimension lower
   bound `MeasureTheory.orthEquipartitionLowerBound`, subset-sum factors
   `MvPolynomial.subsetSumFactor`, partition polynomials `MvPolynomial.equipartitionPoly`, and
   truncated monomial ideals `MvPolynomial.musinIdeal`, with nonvanishing, homogeneity, total
   degree, symmetry, and exponent-support membership characterizations.

## Main declarations

- `AffineSubspace.IsEuclideanHyperplane`, `AffineSubspace.isEuclideanHyperplane_def`,
  `AffineSubspace.isEuclideanHyperplane_iff`, `AffineSubspace.IsEuclideanHyperplane.one_le_dim`,
  `AffineSubspace.IsEuclideanHyperplane.ne_top`,
  `AffineSubspace.IsEuclideanHyperplane.exists_unit_normal`.
- `EuclideanSpace.hyperplaneOfNormal`, `EuclideanSpace.hyperplaneOfNormal_def`,
  `EuclideanSpace.direction_hyperplaneOfNormal`, `EuclideanSpace.mem_hyperplaneOfNormal_iff`,
  `EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal`,
  `EuclideanSpace.hyperplaneOfNormal_eq_iff`.
- `AffineSubspace.AreOrthogonalHyperplanes`, `AffineSubspace.areOrthogonalHyperplanes_def`,
  `AffineSubspace.areOrthogonalHyperplanes_iff`, `AffineSubspace.AreOrthogonalHyperplanes.symm`,
  `EuclideanSpace.areOrthogonalHyperplanes_hyperplaneOfNormal_iff`,
  `AffineSubspace.IsOrthogonalHyperplaneFamily`, `AffineSubspace.isOrthogonalHyperplaneFamily_def`,
  `AffineSubspace.isOrthogonalHyperplaneFamily_iff`,
  `AffineSubspace.isOrthogonalHyperplaneFamily_iff_exists_orthonormal`,
  `AffineSubspace.IsOrthogonalHyperplaneFamily.le_dim`.
- `EuclideanSpace.openOrthant`, `EuclideanSpace.openOrthant_def`,
  `EuclideanSpace.mem_openOrthant_iff`, `EuclideanSpace.isOpen_openOrthant`,
  `EuclideanSpace.measurableSet_openOrthant`, `EuclideanSpace.disjoint_openOrthant_of_ne`.
- `MeasureTheory.IsHyperplaneNull`, `MeasureTheory.isHyperplaneNull_def`,
  `MeasureTheory.isHyperplaneNull_iff`, `MeasureTheory.isHyperplaneNull_volume`,
  `MeasureTheory.IsHyperplaneNull.of_absolutelyContinuous`.
- `MeasureTheory.IsNormalEquipartition`, `MeasureTheory.isNormalEquipartition_def`,
  `MeasureTheory.isNormalEquipartition_congr_sign`, `MeasureTheory.IsHyperplaneEquipartition`,
  `MeasureTheory.isHyperplaneEquipartition_def`,
  `MeasureTheory.isHyperplaneEquipartition_hyperplaneOfNormal_iff`,
  `MeasureTheory.IsOrthogonalEquipartition`, `MeasureTheory.isOrthogonalEquipartition_def`,
  `MeasureTheory.isOrthogonalEquipartition_iff`,
  `MeasureTheory.exists_isOrthogonalEquipartition_iff`, `MeasureTheory.AdmitsEquipartition`,
  `MeasureTheory.admitsEquipartition_def`, `MeasureTheory.AdmitsOrthogonalEquipartition`,
  `MeasureTheory.admitsOrthogonalEquipartition_def`,
  `MeasureTheory.AdmitsOrthogonalEquipartition.admitsEquipartition`,
  `MeasureTheory.equipartitionDim`, `MeasureTheory.equipartitionDim_def`,
  `MeasureTheory.orthEquipartitionDim`, `MeasureTheory.orthEquipartitionDim_def`.
- `MeasureTheory.equipartitionCondCount`, `MeasureTheory.equipartitionCondCount_def`,
  `MeasureTheory.orthEquipartitionLowerBound`, `MeasureTheory.orthEquipartitionLowerBound_def`.
- `MvPolynomial.equipartitionPoly`, `MvPolynomial.equipartitionPoly_def`,
  `MvPolynomial.musinIdeal`, `MvPolynomial.musinIdeal_def`,
  `MvPolynomial.equipartitionPoly_ne_zero`, `MvPolynomial.equipartitionPoly_pow_ne_zero`,
  `MvPolynomial.isHomogeneous_equipartitionPoly`, `MvPolynomial.totalDegree_equipartitionPoly`,
  `MvPolynomial.isSymmetric_equipartitionPoly`,
  `MvPolynomial.mem_musinIdeal_iff`, `MvPolynomial.notMem_musinIdeal_iff`.
-/

public section

open scoped MeasureTheory RealInnerProductSpace
open MeasureTheory

namespace PaperLib

/-! ### 1. Euclidean Affine Hyperplanes and Orthogonality -/

/-- An affine subspace `H` of `EuclideanSpace ℝ (Fin d)` is an affine hyperplane if it is nonempty
and its direction has dimension `d - 1`, written additively as
`Module.finrank ℝ H.direction + 1 = d`. -/
@[expose]
def AffineSubspace.IsEuclideanHyperplane {d : ℕ}
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  (H : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = d

/-- Definitional unfolding of `AffineSubspace.IsEuclideanHyperplane`. -/
theorem AffineSubspace.isEuclideanHyperplane_def {d : ℕ}
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    AffineSubspace.IsEuclideanHyperplane H =
      ((H : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = d) :=
  rfl

@[simp, grind =]
theorem AffineSubspace.isEuclideanHyperplane_iff {d : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    AffineSubspace.IsEuclideanHyperplane H ↔
      (H : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = d :=
  Iff.rfl

/-- If `EuclideanSpace ℝ (Fin d)` contains an affine hyperplane, then `1 ≤ d`. -/
theorem AffineSubspace.IsEuclideanHyperplane.one_le_dim {d : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hH : AffineSubspace.IsEuclideanHyperplane H) : 1 ≤ d := by
  have h := hH.2
  omega

/-- An affine hyperplane in `EuclideanSpace ℝ (Fin d)` is a proper affine subspace (`H ≠ ⊤`). -/
theorem AffineSubspace.IsEuclideanHyperplane.ne_top {d : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hH : AffineSubspace.IsEuclideanHyperplane H) : H ≠ ⊤ := by
  rintro rfl
  have hdim := hH.2
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdim
  omega

/-- The affine subspace of `EuclideanSpace ℝ (Fin d)` through `c • u` with direction orthogonal to
`u`. When `‖u‖ = 1`, this is the affine hyperplane `{x | inner ℝ u x = c}`. -/
@[expose]
noncomputable def EuclideanSpace.hyperplaneOfNormal {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  AffineSubspace.mk' (c • u) (LinearMap.ker (innerSL ℝ u).toLinearMap)

/-- Definitional unfolding of `EuclideanSpace.hyperplaneOfNormal`. -/
theorem EuclideanSpace.hyperplaneOfNormal_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    hyperplaneOfNormal u c =
      AffineSubspace.mk' (c • u) (LinearMap.ker (innerSL ℝ u).toLinearMap) :=
  rfl

@[simp, grind =]
theorem EuclideanSpace.direction_hyperplaneOfNormal {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (hyperplaneOfNormal u c).direction = LinearMap.ker (innerSL ℝ u).toLinearMap :=
  AffineSubspace.direction_mk' (c • u) (LinearMap.ker (innerSL ℝ u).toLinearMap)

@[simp, grind =]
theorem EuclideanSpace.mem_hyperplaneOfNormal_iff {d : ℕ}
    {u x : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {c : ℝ} :
    x ∈ hyperplaneOfNormal u c ↔ inner ℝ u x = c := by
  rw [hyperplaneOfNormal_def, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_eq_zero]

private lemma ker_innerSL_eq_orthogonal_span {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    LinearMap.ker (innerSL ℝ u).toLinearMap =
      (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

private lemma orthogonal_ker_innerSL {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (LinearMap.ker (innerSL ℝ u).toLinearMap)ᗮ =
      Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [ker_innerSL_eq_orthogonal_span, Submodule.orthogonal_orthogonal]

/-- For every unit vector `u` in `EuclideanSpace ℝ (Fin d)` and real scalar `c`,
`EuclideanSpace.hyperplaneOfNormal u c` is an affine hyperplane. -/
theorem EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (c : ℝ) :
    AffineSubspace.IsEuclideanHyperplane (hyperplaneOfNormal u c) := by
  refine ⟨⟨c • u, SetLike.mem_coe.mpr ?_⟩, ?_⟩
  · rw [hyperplaneOfNormal_def]
    exact AffineSubspace.self_mem_mk' _ _
  · have hu0 : u ≠ 0 := fun h0 ↦ zero_ne_one (h0 ▸ hu |>.symm.trans norm_zero |>.symm)
    have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker (innerSL ℝ u).toLinearMap)
    rw [orthogonal_ker_innerSL, finrank_span_singleton hu0, finrank_euclideanSpace_fin] at hsum
    rw [direction_hyperplaneOfNormal]
    exact hsum

/-- Every affine hyperplane in `EuclideanSpace ℝ (Fin d)` is of the form
`EuclideanSpace.hyperplaneOfNormal u c` for some unit normal vector `u` and offset `c`. -/
theorem AffineSubspace.IsEuclideanHyperplane.exists_unit_normal {d : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hH : AffineSubspace.IsEuclideanHyperplane H) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖u‖ = 1 ∧ H = EuclideanSpace.hyperplaneOfNormal u c := by
  obtain ⟨⟨p, hp⟩, hdim⟩ := hH
  have hsum := Submodule.finrank_add_finrank_orthogonal H.direction
  rw [finrank_euclideanSpace_fin] at hsum
  have horth_dim : Module.finrank ℝ H.directionᗮ = 1 := by omega
  have horth_ne : H.directionᗮ ≠ ⊥ := by
    rintro hb; rw [hb, finrank_bot] at horth_dim; exact Nat.zero_ne_one horth_dim
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hu0 : u ≠ 0 := fun h0 ↦ zero_ne_one (h0 ▸ hu_norm |>.symm.trans norm_zero |>.symm)
  have hu_mem : u ∈ H.directionᗮ := H.directionᗮ.smul_mem ‖v‖⁻¹ hv_mem
  have hspan_eq : Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))) = H.directionᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
      (by rw [finrank_span_singleton hu0, horth_dim])
  have hdir_eq : H.direction = LinearMap.ker (innerSL ℝ u).toLinearMap := by
    rw [ker_innerSL_eq_orthogonal_span, hspan_eq, Submodule.orthogonal_orthogonal]
  refine ⟨u, inner ℝ u p, hu_norm, ?_⟩
  ext x
  rw [EuclideanSpace.mem_hyperplaneOfNormal_iff hu_norm,
    ← AffineSubspace.vsub_right_mem_direction_iff_mem hp, hdir_eq, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, vsub_eq_sub, inner_sub_right, sub_eq_zero]

/-- Two unit-normal hyperplanes in `EuclideanSpace ℝ (Fin d)` coincide if and only if their normal
and offset pairs are equal up to a simultaneous sign flip. -/
theorem EuclideanSpace.hyperplaneOfNormal_eq_iff {d : ℕ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) {c₁ c₂ : ℝ} :
    hyperplaneOfNormal u₁ c₁ = hyperplaneOfNormal u₂ c₂ ↔
      (u₁ = u₂ ∧ c₁ = c₂) ∨ (u₁ = -u₂ ∧ c₁ = -c₂) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hdir : LinearMap.ker (innerSL ℝ u₁).toLinearMap =
        LinearMap.ker (innerSL ℝ u₂).toLinearMap := by
      simpa only [direction_hyperplaneOfNormal] using congr_arg AffineSubspace.direction h
    have hspan :
        Submodule.span ℝ ({u₁} : Set (EuclideanSpace ℝ (Fin d))) =
          Submodule.span ℝ ({u₂} : Set (EuclideanSpace ℝ (Fin d))) := by
      simpa only [orthogonal_ker_innerSL] using congr_arg Submodule.orthogonal hdir
    have hu₁_mem : u₁ ∈ Submodule.span ℝ ({u₂} : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← hspan]
      exact Submodule.mem_span_singleton_self u₁
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hu₁_mem
    have hs_abs : |s| = 1 := by
      have hnorm : ‖s • u₂‖ = ‖u₁‖ := congr_arg norm hs
      rw [norm_smul, Real.norm_eq_abs, hu₁, hu₂, mul_one] at hnorm
      exact hnorm
    have hc₁_mem : c₁ • u₁ ∈ hyperplaneOfNormal u₂ c₂ := by
      rw [← h, hyperplaneOfNormal_def]
      exact AffineSubspace.self_mem_mk' _ _
    rw [mem_hyperplaneOfNormal_iff hu₂, ← hs, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one] at hc₁_mem
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hs_abs with rfl | rfl
    · left
      refine ⟨?_, by linarith⟩
      simpa using hs.symm
    · right
      refine ⟨?_, by linarith⟩
      simpa using hs.symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ext x
      rw [mem_hyperplaneOfNormal_iff hu₁, mem_hyperplaneOfNormal_iff hu₂, inner_neg_left, neg_inj]

/-- Two affine subspaces `H₁` and `H₂` of `EuclideanSpace ℝ (Fin d)` are orthogonal hyperplanes if
both are affine hyperplanes and their normal lines `H₁.directionᗮ` and `H₂.directionᗮ` are
orthogonal submodules. -/
@[expose]
def AffineSubspace.AreOrthogonalHyperplanes {d : ℕ}
    (H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  AffineSubspace.IsEuclideanHyperplane H₁ ∧ AffineSubspace.IsEuclideanHyperplane H₂ ∧
    H₁.directionᗮ ⟂ H₂.directionᗮ

/-- Definitional unfolding of `AffineSubspace.AreOrthogonalHyperplanes`. -/
theorem AffineSubspace.areOrthogonalHyperplanes_def {d : ℕ}
    (H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    AffineSubspace.AreOrthogonalHyperplanes H₁ H₂ =
      (AffineSubspace.IsEuclideanHyperplane H₁ ∧ AffineSubspace.IsEuclideanHyperplane H₂ ∧
        H₁.directionᗮ ⟂ H₂.directionᗮ) :=
  rfl

@[grind =]
theorem AffineSubspace.areOrthogonalHyperplanes_iff {d : ℕ}
    {H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    AffineSubspace.AreOrthogonalHyperplanes H₁ H₂ ↔
      AffineSubspace.IsEuclideanHyperplane H₁ ∧ AffineSubspace.IsEuclideanHyperplane H₂ ∧
        H₁.directionᗮ ⟂ H₂.directionᗮ :=
  Iff.rfl

/-- Symmetry of `AffineSubspace.AreOrthogonalHyperplanes`. -/
@[symm]
theorem AffineSubspace.AreOrthogonalHyperplanes.symm {d : ℕ}
    {H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (h : AffineSubspace.AreOrthogonalHyperplanes H₁ H₂) :
    AffineSubspace.AreOrthogonalHyperplanes H₂ H₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Unit-normal hyperplanes are orthogonal if and only if their unit normals have inner product
`0`. -/
@[grind =]
theorem EuclideanSpace.areOrthogonalHyperplanes_hyperplaneOfNormal_iff {d : ℕ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) {c₁ c₂ : ℝ} :
    AffineSubspace.AreOrthogonalHyperplanes (hyperplaneOfNormal u₁ c₁)
      (hyperplaneOfNormal u₂ c₂) ↔
      inner ℝ u₁ u₂ = 0 := by
  rw [AffineSubspace.areOrthogonalHyperplanes_iff,
    and_iff_right (isEuclideanHyperplane_hyperplaneOfNormal hu₁ c₁),
    and_iff_right (isEuclideanHyperplane_hyperplaneOfNormal hu₂ c₂),
    direction_hyperplaneOfNormal, direction_hyperplaneOfNormal,
    orthogonal_ker_innerSL, orthogonal_ker_innerSL, Submodule.isOrtho_iff_inner_eq]
  refine ⟨fun h ↦ h u₁ (Submodule.mem_span_singleton_self u₁) u₂
    (Submodule.mem_span_singleton_self u₂), fun h x hx y hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [real_inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]

/-- A finite family `H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))` is an orthogonal
hyperplane family if every member is an affine hyperplane and distinct members are orthogonal. -/
@[expose]
def AffineSubspace.IsOrthogonalHyperplaneFamily {d k : ℕ}
    (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, AffineSubspace.IsEuclideanHyperplane (H i)) ∧
    Pairwise fun i j ↦ AffineSubspace.AreOrthogonalHyperplanes (H i) (H j)

/-- Definitional unfolding of `AffineSubspace.IsOrthogonalHyperplaneFamily`. -/
theorem AffineSubspace.isOrthogonalHyperplaneFamily_def {d k : ℕ}
    (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    AffineSubspace.IsOrthogonalHyperplaneFamily H =
      ((∀ i, AffineSubspace.IsEuclideanHyperplane (H i)) ∧
        Pairwise fun i j ↦ AffineSubspace.AreOrthogonalHyperplanes (H i) (H j)) :=
  rfl

@[grind =]
theorem AffineSubspace.isOrthogonalHyperplaneFamily_iff {d k : ℕ}
    {H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    AffineSubspace.IsOrthogonalHyperplaneFamily H ↔
      (∀ i, AffineSubspace.IsEuclideanHyperplane (H i)) ∧
        Pairwise fun i j ↦ AffineSubspace.AreOrthogonalHyperplanes (H i) (H j) :=
  Iff.rfl

/-- A family of `k` affine subspaces in `EuclideanSpace ℝ (Fin d)` is an orthogonal hyperplane
family if and only if it is parameterized by an orthonormal family of `k` unit normals and offsets
`c : Fin k → ℝ`. -/
theorem AffineSubspace.isOrthogonalHyperplaneFamily_iff_exists_orthonormal {d k : ℕ}
    (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    AffineSubspace.IsOrthogonalHyperplaneFamily H ↔
      ∃ (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ),
        Orthonormal ℝ u ∧ ∀ i, H i = EuclideanSpace.hyperplaneOfNormal (u i) (c i) := by
  refine ⟨fun ⟨hH, hpair⟩ ↦ ?_, fun ⟨u, c, hu, hEq⟩ ↦ ?_⟩
  · choose u c hu hEq using fun i ↦ (hH i).exists_unit_normal
    refine ⟨u, c, ⟨hu, fun {i j} hij ↦ ?_⟩, hEq⟩
    have horth : AffineSubspace.AreOrthogonalHyperplanes (H i) (H j) := hpair hij
    rw [hEq i, hEq j, EuclideanSpace.areOrthogonalHyperplanes_hyperplaneOfNormal_iff (hu i) (hu j)]
      at horth
    exact horth
  · refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · rw [hEq i]
      exact EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal (hu.1 i) (c i)
    · dsimp only
      rw [hEq i, hEq j,
        EuclideanSpace.areOrthogonalHyperplanes_hyperplaneOfNormal_iff (hu.1 i) (hu.1 j)]
      exact hu.2 hij

/-- An orthogonal family of `k` affine hyperplanes in `EuclideanSpace ℝ (Fin d)` has size at most
`d`. -/
theorem AffineSubspace.IsOrthogonalHyperplaneFamily.le_dim {d k : ℕ}
    {H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hH : AffineSubspace.IsOrthogonalHyperplaneFamily H) : k ≤ d := by
  obtain ⟨u, _, hu, _⟩ :=
    (AffineSubspace.isOrthogonalHyperplaneFamily_iff_exists_orthonormal H).mp hH
  have hle := hu.linearIndependent.fintype_card_le_finrank
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hle

/-! ### 2. Open Orthants, Hyperplane-Null Measures, and Equipartitions -/

/-- Given normal vectors `u : Fin k → EuclideanSpace ℝ (Fin d)`, offsets `c : Fin k → ℝ`, an index
subset `I : Finset (Fin k)`, and a sign pattern `ε : I → Bool`, `EuclideanSpace.openOrthant` is the
open polyhedral region defined by strict inequalities `c i < inner ℝ (u i) x` (when `ε i = true`)
and `inner ℝ (u i) x < c i` (when `ε i = false`) for `i ∈ I`. -/
@[expose]
def EuclideanSpace.openOrthant {d k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (ε : I → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : I, if ε i then c i.1 < inner ℝ (u i.1) x else inner ℝ (u i.1) x < c i.1}

/-- Definitional unfolding of `EuclideanSpace.openOrthant`. -/
theorem EuclideanSpace.openOrthant_def {d k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (ε : I → Bool) :
    openOrthant u c I ε =
      {x | ∀ i : I, if ε i then c i.1 < inner ℝ (u i.1) x else inner ℝ (u i.1) x < c i.1} :=
  rfl

@[grind =]
theorem EuclideanSpace.mem_openOrthant_iff {d k : ℕ}
    {u : Fin k → EuclideanSpace ℝ (Fin d)} {c : Fin k → ℝ}
    {I : Finset (Fin k)} {ε : I → Bool} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openOrthant u c I ε ↔
      ∀ i : I, if ε i then c i.1 < inner ℝ (u i.1) x else inner ℝ (u i.1) x < c i.1 :=
  Iff.rfl

/-- Every `EuclideanSpace.openOrthant` is an open subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem EuclideanSpace.isOpen_openOrthant {d k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (ε : I → Bool) : IsOpen (openOrthant u c I ε) := by
  have heq : openOrthant u c I ε =
      ⋂ i : I, {x | if ε i then c i.1 < inner ℝ (u i.1) x else inner ℝ (u i.1) x < c i.1} := by
    ext x
    simp only [mem_openOrthant_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  cases ε i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact isOpen_lt (by fun_prop) continuous_const
  · simp only [↓reduceIte]
    exact isOpen_lt continuous_const (by fun_prop)

/-- Every `EuclideanSpace.openOrthant` is a Borel-measurable subset of
`EuclideanSpace ℝ (Fin d)`. -/
theorem EuclideanSpace.measurableSet_openOrthant {d k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (ε : I → Bool) : MeasurableSet (openOrthant u c I ε) :=
  (isOpen_openOrthant u c I ε).measurableSet

/-- Distinct sign patterns `ε₁ ≠ ε₂` on the same index subset `I` determine disjoint open
orthants. -/
theorem EuclideanSpace.disjoint_openOrthant_of_ne {d k : ℕ}
    {u : Fin k → EuclideanSpace ℝ (Fin d)} {c : Fin k → ℝ}
    {I : Finset (Fin k)} {ε₁ ε₂ : I → Bool} (hne : ε₁ ≠ ε₂) :
    Disjoint (openOrthant u c I ε₁) (openOrthant u c I ε₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h₁ := hx₁ i
  have h₂ := hx₂ i
  cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i
  · exact hi (hε₁.trans hε₂.symm)
  · simp only [hε₁, Bool.false_eq_true, ↓reduceIte] at h₁
    simp only [hε₂, ↓reduceIte] at h₂
    exact lt_asymm h₁ h₂
  · simp only [hε₁, ↓reduceIte] at h₁
    simp only [hε₂, Bool.false_eq_true, ↓reduceIte] at h₂
    exact lt_asymm h₁ h₂
  · exact hi (hε₁.trans hε₂.symm)

/-- A measure `μ` on `EuclideanSpace ℝ (Fin d)` is hyperplane-null if it assigns measure zero to
every affine hyperplane. -/
@[expose]
def MeasureTheory.IsHyperplaneNull {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
    AffineSubspace.IsEuclideanHyperplane H → μ (H : Set (EuclideanSpace ℝ (Fin d))) = 0

/-- Definitional unfolding of `MeasureTheory.IsHyperplaneNull`. -/
theorem MeasureTheory.isHyperplaneNull_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsHyperplaneNull μ =
      (∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        AffineSubspace.IsEuclideanHyperplane H → μ (H : Set (EuclideanSpace ℝ (Fin d))) = 0) :=
  rfl

@[grind =]
theorem MeasureTheory.isHyperplaneNull_iff {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsHyperplaneNull μ ↔
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        AffineSubspace.IsEuclideanHyperplane H → μ (H : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  Iff.rfl

/-- Lebesgue `volume` on `EuclideanSpace ℝ (Fin d)` assigns measure zero to every affine
hyperplane. -/
theorem MeasureTheory.isHyperplaneNull_volume (d : ℕ) :
    IsHyperplaneNull (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  fun H hH ↦ Measure.addHaar_affineSubspace volume H hH.ne_top

/-- Every measure on `EuclideanSpace ℝ (Fin d)` that is absolutely continuous with respect to
Lebesgue `volume` is hyperplane-null. -/
theorem MeasureTheory.IsHyperplaneNull.of_absolutelyContinuous {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (h : μ ≪ volume) : IsHyperplaneNull μ :=
  fun H hH ↦ h (isHyperplaneNull_volume d H hH)

/-- Normal-vector $(k, n)$-equipartition predicate: for every measure `μ r` (`r : Fin m`), every
$n$-element index subset `I ⊆ Fin k`, and every sign pattern `ε : I → Bool`, the open orthant
`EuclideanSpace.openOrthant u c I ε` has measure $2^{-n} \mu_r(\mathbb{R}^d)$, expressed
multiplicatively in `ENNReal` as `2 ^ n * μ r (openOrthant u c I ε) = μ r Set.univ`. -/
@[expose]
def MeasureTheory.IsNormalEquipartition {d m k : ℕ} (n : ℕ)
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (r : Fin m) (I : Finset (Fin k)), I.card = n → ∀ ε : I → Bool,
    (2 : ENNReal) ^ n * μ r (EuclideanSpace.openOrthant u c I ε) = μ r Set.univ

/-- Definitional unfolding of `MeasureTheory.IsNormalEquipartition`. -/
theorem MeasureTheory.isNormalEquipartition_def {d m k : ℕ} (n : ℕ)
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    IsNormalEquipartition n u c μ =
      (∀ (r : Fin m) (I : Finset (Fin k)), I.card = n → ∀ ε : I → Bool,
        (2 : ENNReal) ^ n * μ r (EuclideanSpace.openOrthant u c I ε) = μ r Set.univ) :=
  rfl

private lemma isNormalEquipartition_imp_of_sign {d m k n : ℕ}
    {u₁ u₂ : Fin k → EuclideanSpace ℝ (Fin d)} {c₁ c₂ : Fin k → ℝ}
    (h : ∀ i, (u₂ i = u₁ i ∧ c₂ i = c₁ i) ∨ (u₂ i = -u₁ i ∧ c₂ i = -c₁ i))
    {μ : Fin m → _root_.MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    (heq : MeasureTheory.IsNormalEquipartition n u₁ c₁ μ) :
    MeasureTheory.IsNormalEquipartition n u₂ c₂ μ := by
  classical
  intro r I hcard ε
  let ε' : I → Bool := fun i ↦ if u₂ i.1 = u₁ i.1 ∧ c₂ i.1 = c₁ i.1 then ε i else !ε i
  have horth : EuclideanSpace.openOrthant u₂ c₂ I ε = EuclideanSpace.openOrthant u₁ c₁ I ε' := by
    ext x
    simp only [EuclideanSpace.mem_openOrthant_iff]
    refine forall_congr' fun i ↦ ?_
    by_cases hsame : u₂ i.1 = u₁ i.1 ∧ c₂ i.1 = c₁ i.1
    · have hε' : ε' i = ε i := by simp only [ε', hsame, and_self, ↓reduceIte]
      rw [hε', hsame.1, hsame.2]
    · rcases h i.1 with h₁ | ⟨hu, hc⟩
      · exact absurd h₁ hsame
      · have hε' : ε' i = !ε i := by simp only [ε', hsame, ↓reduceIte]
        rw [hε', hu, hc, inner_neg_left]
        cases ε i <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, neg_lt_neg_iff]
  rw [horth]
  exact heq r I hcard ε'

/-- `MeasureTheory.IsNormalEquipartition` is invariant under independent sign flips of the pairs
`(u i, c i)`. -/
theorem MeasureTheory.isNormalEquipartition_congr_sign {d m k n : ℕ}
    {u₁ u₂ : Fin k → EuclideanSpace ℝ (Fin d)} {c₁ c₂ : Fin k → ℝ}
    (h : ∀ i, (u₂ i = u₁ i ∧ c₂ i = c₁ i) ∨ (u₂ i = -u₁ i ∧ c₂ i = -c₁ i))
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    IsNormalEquipartition n u₁ c₁ μ ↔ IsNormalEquipartition n u₂ c₂ μ := by
  refine ⟨isNormalEquipartition_imp_of_sign h, isNormalEquipartition_imp_of_sign fun i ↦ ?_⟩
  rcases h i with ⟨hu, hc⟩ | ⟨hu, hc⟩
  · exact Or.inl ⟨hu.symm, hc.symm⟩
  · exact Or.inr ⟨by rw [hu, neg_neg], by rw [hc, neg_neg]⟩

/-- A family `H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))` is a $(k, n)$-equipartition
of `μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))` if each `H i` is an affine hyperplane and `H`
is represented by unit normals `u` and offsets `c` satisfying
`MeasureTheory.IsNormalEquipartition n u c μ`. -/
@[expose]
def MeasureTheory.IsHyperplaneEquipartition {d m k : ℕ} (n : ℕ)
    (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, AffineSubspace.IsEuclideanHyperplane (H i)) ∧
    ∃ (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ),
      (∀ i, ‖u i‖ = 1 ∧ H i = EuclideanSpace.hyperplaneOfNormal (u i) (c i)) ∧
        IsNormalEquipartition n u c μ

/-- Definitional unfolding of `MeasureTheory.IsHyperplaneEquipartition`. -/
theorem MeasureTheory.isHyperplaneEquipartition_def {d m k : ℕ} (n : ℕ)
    (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    IsHyperplaneEquipartition n H μ =
      ((∀ i, AffineSubspace.IsEuclideanHyperplane (H i)) ∧
        ∃ (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ),
          (∀ i, ‖u i‖ = 1 ∧ H i = EuclideanSpace.hyperplaneOfNormal (u i) (c i)) ∧
            IsNormalEquipartition n u c μ) :=
  rfl

/-- For unit vectors `u : Fin k → EuclideanSpace ℝ (Fin d)` and offsets `c : Fin k → ℝ`, the
associated hyperplanes `hyperplaneOfNormal (u i) (c i)` form a $(k, n)$-equipartition of `μ` if and
only if `(u, c)` satisfies `MeasureTheory.IsNormalEquipartition n u c μ`. -/
theorem MeasureTheory.isHyperplaneEquipartition_hyperplaneOfNormal_iff {d m k n : ℕ}
    {u : Fin k → EuclideanSpace ℝ (Fin d)} (hu : ∀ i, ‖u i‖ = 1) (c : Fin k → ℝ)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    IsHyperplaneEquipartition n (fun i ↦ EuclideanSpace.hyperplaneOfNormal (u i) (c i)) μ ↔
      IsNormalEquipartition n u c μ := by
  refine ⟨fun ⟨_, u', c', huc', hnorm⟩ ↦ ?_,
    fun hnorm ↦ ⟨fun i ↦ EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal (hu i) (c i),
      u, c, fun i ↦ ⟨hu i, rfl⟩, hnorm⟩⟩
  have hsign : ∀ i, (u i = u' i ∧ c i = c' i) ∨ (u i = -u' i ∧ c i = -c' i) := fun i ↦
    (EuclideanSpace.hyperplaneOfNormal_eq_iff (hu i) (huc' i).1).mp (huc' i).2
  exact (isNormalEquipartition_congr_sign hsign μ).mp hnorm

/-- A family `H` of `k` affine subspaces in `EuclideanSpace ℝ (Fin d)` is an orthogonal
$(k, n)$-equipartition of `μ` if `H` is an orthogonal hyperplane family and a
$(k, n)$-equipartition of `μ`. -/
@[expose]
def MeasureTheory.IsOrthogonalEquipartition {d m k : ℕ} (n : ℕ)
    (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  AffineSubspace.IsOrthogonalHyperplaneFamily H ∧ IsHyperplaneEquipartition n H μ

/-- Definitional unfolding of `MeasureTheory.IsOrthogonalEquipartition`. -/
theorem MeasureTheory.isOrthogonalEquipartition_def {d m k : ℕ} (n : ℕ)
    (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    IsOrthogonalEquipartition n H μ =
      (AffineSubspace.IsOrthogonalHyperplaneFamily H ∧ IsHyperplaneEquipartition n H μ) :=
  rfl

@[simp, grind =]
theorem MeasureTheory.isOrthogonalEquipartition_iff {d m k n : ℕ}
    {H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} :
    IsOrthogonalEquipartition n H μ ↔
      AffineSubspace.IsOrthogonalHyperplaneFamily H ∧ IsHyperplaneEquipartition n H μ :=
  Iff.rfl

/-- A family of measures `μ` in `EuclideanSpace ℝ (Fin d)` admits an orthogonal
$(k, n)$-equipartition if and only if there exist an orthonormal family `u` of `k` vectors and
offsets `c` satisfying `MeasureTheory.IsNormalEquipartition n u c μ`. -/
theorem MeasureTheory.exists_isOrthogonalEquipartition_iff {d m k n : ℕ}
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    (∃ H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsOrthogonalEquipartition n H μ) ↔
      ∃ (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ),
        Orthonormal ℝ u ∧ IsNormalEquipartition n u c μ := by
  refine ⟨fun ⟨H, horth, hequi⟩ ↦ ?_, fun ⟨u, c, hu, hnorm⟩ ↦ ?_⟩
  · obtain ⟨u, c, hu, hEq⟩ :=
      (AffineSubspace.isOrthogonalHyperplaneFamily_iff_exists_orthonormal H).mp horth
    have hH : H = fun i ↦ EuclideanSpace.hyperplaneOfNormal (u i) (c i) := funext hEq
    rw [hH, isHyperplaneEquipartition_hyperplaneOfNormal_iff hu.1 c μ] at hequi
    exact ⟨u, c, hu, hequi⟩
  · refine ⟨fun i ↦ EuclideanSpace.hyperplaneOfNormal (u i) (c i),
      (AffineSubspace.isOrthogonalHyperplaneFamily_iff_exists_orthonormal _).mpr
        ⟨u, c, hu, fun _ ↦ rfl⟩,
      (isHyperplaneEquipartition_hyperplaneOfNormal_iff hu.1 c μ).mpr hnorm⟩

/-- Dimension `d` admits $(k, n)$-equipartitions of `m` measures if every collection of `m` finite
hyperplane-null Borel measures on `EuclideanSpace ℝ (Fin d)` admits a $(k, n)$-equipartition by
affine hyperplanes. -/
@[expose]
def MeasureTheory.AdmitsEquipartition (d m k n : ℕ) : Prop :=
  ∀ (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))),
    (∀ r, IsFiniteMeasure (μ r)) → (∀ r, IsHyperplaneNull (μ r)) →
      ∃ H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        IsHyperplaneEquipartition n H μ

/-- Definitional unfolding of `MeasureTheory.AdmitsEquipartition`. -/
theorem MeasureTheory.admitsEquipartition_def (d m k n : ℕ) :
    AdmitsEquipartition d m k n =
      (∀ (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))),
        (∀ r, IsFiniteMeasure (μ r)) → (∀ r, IsHyperplaneNull (μ r)) →
          ∃ H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
            IsHyperplaneEquipartition n H μ) :=
  rfl

/-- Dimension `d` admits orthogonal $(k, n)$-equipartitions of `m` measures if every collection of
`m` finite hyperplane-null Borel measures on `EuclideanSpace ℝ (Fin d)` admits an orthogonal
$(k, n)$-equipartition. -/
@[expose]
def MeasureTheory.AdmitsOrthogonalEquipartition (d m k n : ℕ) : Prop :=
  ∀ (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))),
    (∀ r, IsFiniteMeasure (μ r)) → (∀ r, IsHyperplaneNull (μ r)) →
      ∃ H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        IsOrthogonalEquipartition n H μ

/-- Definitional unfolding of `MeasureTheory.AdmitsOrthogonalEquipartition`. -/
theorem MeasureTheory.admitsOrthogonalEquipartition_def (d m k n : ℕ) :
    AdmitsOrthogonalEquipartition d m k n =
      (∀ (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))),
        (∀ r, IsFiniteMeasure (μ r)) → (∀ r, IsHyperplaneNull (μ r)) →
          ∃ H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
            IsOrthogonalEquipartition n H μ) :=
  rfl

/-- Every dimension admitting orthogonal $(k, n)$-equipartitions of `m` measures also admits
unrestricted $(k, n)$-equipartitions of `m` measures. -/
theorem MeasureTheory.AdmitsOrthogonalEquipartition.admitsEquipartition {d m k n : ℕ}
    (h : AdmitsOrthogonalEquipartition d m k n) : AdmitsEquipartition d m k n :=
  fun μ hfin hnull ↦ let ⟨H, hH⟩ := h μ hfin hnull; ⟨H, hH.2⟩

/-- Minimal dimension $\Delta(m, k, n) = \inf \{d \in \mathbb{N} \mid
\mathrm{AdmitsEquipartition}\,d\,m\,k\,n\}$ (taking the `ℕ`-infimum value `0` if the set is
empty). -/
@[expose]
noncomputable def MeasureTheory.equipartitionDim (m k n : ℕ) : ℕ :=
  sInf {d : ℕ | AdmitsEquipartition d m k n}

/-- Definitional unfolding of `MeasureTheory.equipartitionDim`. -/
theorem MeasureTheory.equipartitionDim_def (m k n : ℕ) :
    equipartitionDim m k n = sInf {d : ℕ | AdmitsEquipartition d m k n} :=
  rfl

/-- Minimal dimension $\Delta^*(m, k, n) = \inf \{d \in \mathbb{N} \mid
\mathrm{AdmitsOrthogonalEquipartition}\,d\,m\,k\,n\}$ (taking the `ℕ`-infimum value `0` if the set
is empty). -/
@[expose]
noncomputable def MeasureTheory.orthEquipartitionDim (m k n : ℕ) : ℕ :=
  sInf {d : ℕ | AdmitsOrthogonalEquipartition d m k n}

/-- Definitional unfolding of `MeasureTheory.orthEquipartitionDim`. -/
theorem MeasureTheory.orthEquipartitionDim_def (m k n : ℕ) :
    orthEquipartitionDim m k n = sInf {d : ℕ | AdmitsOrthogonalEquipartition d m k n} :=
  rfl

/-! ### 3. Combinatorial Counts and Musin Partition Polynomials -/

open _root_.MvPolynomial (X monomial symmetricSubalgebra IsHomogeneous
  X_pow_eq_monomial mem_ideal_span_monomial_image)

/-- Number of nontrivial Walsh parity conditions $\alpha_n(k) = \sum_{j = 1}^n \binom{k}{j}$ per
measure in a $(k, n)$-equipartition. -/
@[expose]
def MeasureTheory.equipartitionCondCount (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, k.choose j

/-- Definitional unfolding of `MeasureTheory.equipartitionCondCount`. -/
theorem MeasureTheory.equipartitionCondCount_def (k n : ℕ) :
    equipartitionCondCount k n = ∑ j ∈ Finset.Icc 1 n, k.choose j :=
  rfl

/-- Degrees-of-freedom lower bound
$R(m, k, n) = \lceil m \alpha_n(k) / k + (k - 1) / 2 \rceil_+$ for orthogonal
$(k, n)$-equipartitions of $m$ measures. -/
@[expose]
def MeasureTheory.orthEquipartitionLowerBound (m k n : ℕ) : ℕ :=
  ⌈(m * equipartitionCondCount k n : ℚ) / k + ((k : ℚ) - 1) / 2⌉₊

/-- Definitional unfolding of `MeasureTheory.orthEquipartitionLowerBound`. -/
theorem MeasureTheory.orthEquipartitionLowerBound_def (m k n : ℕ) :
    orthEquipartitionLowerBound m k n =
      ⌈(m * equipartitionCondCount k n : ℚ) / k + ((k : ℚ) - 1) / 2⌉₊ :=
  rfl

/-- Musin's equipartition polynomial $P_{k, n} = \prod_{j = 1}^n Q_{k, j}$ in
`MvPolynomial (Fin k) (ZMod 2)`. -/
@[expose]
noncomputable def MvPolynomial.equipartitionPoly (k n : ℕ) : MvPolynomial (Fin k) (ZMod 2) :=
  ∏ j ∈ Finset.Icc 1 n, subsetSumFactor k j

/-- Definitional unfolding of `MvPolynomial.equipartitionPoly`. -/
theorem MvPolynomial.equipartitionPoly_def (k n : ℕ) :
    equipartitionPoly k n = ∏ j ∈ Finset.Icc 1 n, subsetSumFactor k j :=
  rfl

/-- Musin's Stiefel cohomology truncation ideal generated by
$X_i^{d + 1 - i}$ for $i \in \mathrm{Fin}\,k$ in `MvPolynomial (Fin k) (ZMod 2)`. -/
@[expose]
noncomputable def MvPolynomial.musinIdeal (k d : ℕ) :
    Ideal (MvPolynomial (Fin k) (ZMod 2)) :=
  Ideal.span (Set.range fun i : Fin k ↦ (X i : MvPolynomial (Fin k) (ZMod 2)) ^ (d + 1 - i.val))

/-- Definitional unfolding of `MvPolynomial.musinIdeal`. -/
theorem MvPolynomial.musinIdeal_def (k d : ℕ) :
    musinIdeal k d =
      Ideal.span
        (Set.range fun i : Fin k ↦ (X i : MvPolynomial (Fin k) (ZMod 2)) ^ (d + 1 - i.val)) :=
  rfl

/-- Musin's equipartition polynomial `MvPolynomial.equipartitionPoly k n` is nonzero for all
`k, n : ℕ`. -/
theorem MvPolynomial.equipartitionPoly_ne_zero (k n : ℕ) : equipartitionPoly k n ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [equipartitionPoly_def, Finset.prod_ne_zero_iff]
  intro j hj
  exact subsetSumFactor_ne_zero (Finset.mem_Icc.mp hj).1

/-- Every power `MvPolynomial.equipartitionPoly k n ^ m` is nonzero in
`MvPolynomial (Fin k) (ZMod 2)`. -/
theorem MvPolynomial.equipartitionPoly_pow_ne_zero (k n m : ℕ) :
    equipartitionPoly k n ^ m ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact pow_ne_zero m (equipartitionPoly_ne_zero k n)

/-- Musin's equipartition polynomial `MvPolynomial.equipartitionPoly k n` is homogeneous of degree
`MeasureTheory.equipartitionCondCount k n`. -/
theorem MvPolynomial.isHomogeneous_equipartitionPoly (k n : ℕ) :
    (equipartitionPoly k n).IsHomogeneous (MeasureTheory.equipartitionCondCount k n) := by
  rw [equipartitionPoly_def, MeasureTheory.equipartitionCondCount_def]
  exact IsHomogeneous.prod (Finset.Icc 1 n) (subsetSumFactor k) (fun j ↦ k.choose j)
    fun j hj ↦ isHomogeneous_subsetSumFactor (Finset.mem_Icc.mp hj).1

@[simp, grind =]
theorem MvPolynomial.totalDegree_equipartitionPoly (k n : ℕ) :
    (equipartitionPoly k n).totalDegree = MeasureTheory.equipartitionCondCount k n :=
  (isHomogeneous_equipartitionPoly k n).totalDegree (equipartitionPoly_ne_zero k n)

/-- Musin's equipartition polynomial `MvPolynomial.equipartitionPoly k n` is symmetric. -/
theorem MvPolynomial.isSymmetric_equipartitionPoly (k n : ℕ) :
    (equipartitionPoly k n).IsSymmetric :=
  (symmetricSubalgebra (Fin k) (ZMod 2)).prod_mem fun j _ ↦ isSymmetric_subsetSumFactor k j

/-- A polynomial `p` lies in `MvPolynomial.musinIdeal k d` if and only if every exponent vector
`α ∈ p.support` satisfies `d + 1 - i.val ≤ α i` for at least one coordinate `i : Fin k`. -/
theorem MvPolynomial.mem_musinIdeal_iff {k d : ℕ} {p : MvPolynomial (Fin k) (ZMod 2)} :
    p ∈ musinIdeal k d ↔ ∀ α ∈ p.support, ∃ i : Fin k, d + 1 - i.val ≤ α i := by
  have hgen :
      (Set.range fun i : Fin k ↦ (X i : MvPolynomial (Fin k) (ZMod 2)) ^ (d + 1 - i.val)) =
        (fun m ↦ monomial m (1 : ZMod 2)) ''
          Set.range (fun i : Fin k ↦ Finsupp.single i (d + 1 - i.val)) := by
    ext q
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, X_pow_eq_monomial]
  rw [musinIdeal_def, hgen, mem_ideal_span_monomial_image]
  refine forall₂_congr fun α _ ↦ ?_
  simp only [Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun i ↦ ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · simpa only [Finsupp.single_eq_same] using h i
  · by_cases hij : i = j
    · subst hij
      simpa only [Finsupp.single_eq_same] using h
    · simp only [Finsupp.single_eq_of_ne' hij, zero_le]

/-- A polynomial `p` does not lie in `MvPolynomial.musinIdeal k d` if and only if some exponent
vector `α ∈ p.support` satisfies `α i < d + 1 - i.val` for every coordinate `i : Fin k`. -/
theorem MvPolynomial.notMem_musinIdeal_iff {k d : ℕ} {p : MvPolynomial (Fin k) (ZMod 2)} :
    p ∉ musinIdeal k d ↔ ∃ α ∈ p.support, ∀ i : Fin k, α i < d + 1 - i.val := by
  rw [mem_musinIdeal_iff]
  push Not
  rfl

end PaperLib
