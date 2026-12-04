module

public import PaperLib.Analysis.BanachLatticeAlgebra.ComplexSpectrum

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Complex Order Ideals, the Complex Principal-Unit Ideal, and Wickstead's Representation Question

This module develops solid complex order ideals, the structure and isometric Kakutani–Martignon
representation of the complex principal-unit ideal `(A_ℂ)_1 = (A_1)_ℂ` of a unital Banach lattice
algebra, and Wickstead's isometric regular-operator representation question under standard Lean
axioms:

1. **Complex order ideals and disjoint complements**: `IsComplexOrderIdeal`,
   `realPartOrderIdeal`, `complexOrderIdeal`, and `complexDisjointComplement` on
   `BanachLatticeAlgebra.BanachLatticeComplexification X`, characterizing solid `ℂ`-subspaces as
   complexifications of real order ideals.
2. **Complex principal-unit ideal (`embedOrderUnitIdeal`, `norm_embedOrderUnitIdeal`)**: for any
   unital Banach lattice algebra `A`, `(A_ℂ)_1` coincides with `(A_1)_ℂ`, forms a direct-sum
   projection band `A_ℂ = (A_ℂ)_1 ⊕ ((A_ℂ)_1)^d` via `complexUnitBandProj`, is inverse-closed in
   `A_ℂ` with `spectrum ℂ (embedOrderUnitIdeal z) = spectrum ℂ z`, embeds isometrically onto
   `C(K, ℂ)`, and under `[NormOneClass A]` satisfies `‖embedOrderUnitIdeal z‖ = ‖z‖`,
   `ENNReal.ofReal ‖embedOrderUnitIdeal z‖ = spectralRadius ℂ (embedOrderUnitIdeal z)`, and the
   real ambient-norm identity
   `BanachLatticeAlgebra.OrderUnitIdeal.norm_val_eq_norm : ‖(x.val : A)‖ = ‖x‖`.
3. **Wickstead's isometric representation conjecture**: `HasIsometricRegularOperatorRepresentation`,
   `WicksteadRepresentationConjectureUniv`, and `WicksteadRepresentationConjecture` (Wickstead,
   *Positivity* 21 (2017), Question 5.3), together with unconditional positive proofs for
   `BanachLatticeAlgebra.RegularOperator X X` (Dedekind complete `X`) and every unital
   `AM`-algebra.

## Main declarations

- `BanachLatticeAlgebra.BanachLatticeComplexification.IsComplexOrderIdeal`,
  `realPartOrderIdeal`, `isComplexOrderIdeal_iff_realPartOrderIdeal`, `complexOrderIdeal`,
  `complexDisjointComplement`, `mem_complexOrderIdeal_one_iff`, `embedOrderUnitIdeal`,
  `complexUnitBandProj`, `isCompl_complexOrderIdeal_one`, `inv_mem_complexOrderIdeal_one`,
  `isUnit_embedOrderUnitIdeal_iff`, `spectrum_embedOrderUnitIdeal`,
  `exists_algEquiv_continuousMap_orderUnitIdeal`,
  `ofReal_norm_eq_spectralRadius_orderUnitIdeal`, `norm_embedOrderUnitIdeal`,
  `ofReal_norm_eq_spectralRadius_embedOrderUnitIdeal`,
  `BanachLatticeAlgebra.OrderUnitIdeal.norm_val_eq_norm`,
  `BanachLatticeAlgebra.OrderUnitIdeal.exists_algEquiv_continuousMap_norm_val`
- `BanachLatticeAlgebra.HasIsometricRegularOperatorRepresentation`,
  `BanachLatticeAlgebra.WicksteadRepresentationConjectureUniv`,
  `BanachLatticeAlgebra.WicksteadRepresentationConjecture`,
  `BanachLatticeAlgebra.RegularOperator.hasIsometricRegularOperatorRepresentation`,
  `BanachLatticeAlgebra.IsAMAlgebraWithUnit.hasIsometricRegularOperatorRepresentation`
-/

public section

open Filter Metric Topology
open scoped ENNReal BanachLatticeAlgebra.Instances
open BanachLatticeAlgebra (IsLatticeOrderedRing IsNonnegElem IsAMAlgebraWithUnit
  orderUnitSubmodule mem_orderUnitSubmodule_iff OrderUnitIdeal RegularOperator CentralOperator)

universe u

/-! ### Section 1: Complex Order Ideals and Disjoint Complements -/

namespace BanachLatticeAlgebra.BanachLatticeComplexification

section ComplexOrderIdeals
variable {X : Type u}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]

/-- A `ℂ`-linear subspace `I` of `BanachLatticeComplexification X` is a *complex order ideal*
(solid complex subspace) if `z ∈ I` and `complexAbs w ≤ complexAbs z` imply `w ∈ I`. -/
def IsComplexOrderIdeal (I : Submodule ℂ (BanachLatticeComplexification X)) : Prop :=
  ∀ ⦃z w : BanachLatticeComplexification X⦄, z ∈ I → complexAbs w ≤ complexAbs z → w ∈ I

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X] in
theorem isComplexOrderIdeal_def (I : Submodule ℂ (BanachLatticeComplexification X)) :
    IsComplexOrderIdeal I =
      ∀ ⦃z w : BanachLatticeComplexification X⦄, z ∈ I → complexAbs w ≤ complexAbs z → w ∈ I := by
  rfl

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X] in
@[simp, grind =]
theorem isComplexOrderIdeal_iff {I : Submodule ℂ (BanachLatticeComplexification X)} :
    IsComplexOrderIdeal I ↔
      ∀ ⦃z w : BanachLatticeComplexification X⦄, z ∈ I → complexAbs w ≤ complexAbs z → w ∈ I := by
  rfl

/-- Real slice `I ∩ X = {x : X | ofReal x ∈ I}` of a complex subspace `I` of
`BanachLatticeComplexification X`. -/
noncomputable def realPartOrderIdeal
    (I : Submodule ℂ (BanachLatticeComplexification X)) : Submodule ℝ X :=
  (I.restrictScalars ℝ).comap ofReal

theorem realPartOrderIdeal_def (I : Submodule ℂ (BanachLatticeComplexification X)) :
    realPartOrderIdeal I = (I.restrictScalars ℝ).comap ofReal := by rfl

@[simp, grind =]
theorem mem_realPartOrderIdeal_iff {I : Submodule ℂ (BanachLatticeComplexification X)} {x : X} :
    x ∈ realPartOrderIdeal I ↔ ofReal x ∈ I := by rfl

/-- **Real-Slice Characterization of Complex Order Ideals**: a `ℂ`-subspace `I` of
`BanachLatticeComplexification X` is a complex order ideal if and only if `realPartOrderIdeal I` is
a real order ideal in `X` and `z ∈ I ↔ z.re ∈ realPartOrderIdeal I ∧ z.im ∈ realPartOrderIdeal I`.
-/
theorem isComplexOrderIdeal_iff_realPartOrderIdeal
    {I : Submodule ℂ (BanachLatticeComplexification X)} :
    IsComplexOrderIdeal I ↔
      VectorLattice.IsOrderIdeal (realPartOrderIdeal I) ∧
        ∀ z : BanachLatticeComplexification X,
          z ∈ I ↔ z.re ∈ realPartOrderIdeal I ∧ z.im ∈ realPartOrderIdeal I := by
  refine ⟨fun hI ↦ ⟨fun x y hxy hy ↦ ?_, fun z ↦ ⟨fun hz ↦ ⟨?_, ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩⟩,
    fun ⟨hord, hmem⟩ z w hz hle ↦ ?_⟩
  · rw [mem_realPartOrderIdeal_iff] at hy ⊢
    exact hI hy (by rwa [complexAbs_ofReal, complexAbs_ofReal])
  · rw [mem_realPartOrderIdeal_iff]
    exact hI hz ((complexAbs_ofReal z.re).trans_le (abs_re_le_complexAbs z))
  · rw [mem_realPartOrderIdeal_iff]
    exact hI hz ((complexAbs_ofReal z.im).trans_le (abs_im_le_complexAbs z))
  · rw [← ofReal_re_add_I_smul_ofReal_im z]
    exact I.add_mem hre (I.smul_mem Complex.I him)
  · obtain ⟨hzre, hzim⟩ := (hmem z).mp hz
    have hsum_mem : |z.re| + |z.im| ∈ realPartOrderIdeal I :=
      (realPartOrderIdeal I).add_mem (hord.abs_mem hzre) (hord.abs_mem hzim)
    have hmaj : complexAbs w ≤ |z.re| + |z.im| :=
      hle.trans (complexAbs_le_abs_re_add_abs_im z)
    have habs_sum : |(|z.re| + |z.im|)| = |z.re| + |z.im| :=
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    exact (hmem w).mpr
      ⟨hord (habs_sum.symm ▸ (abs_re_le_complexAbs w).trans hmaj) hsum_mem,
       hord (habs_sum.symm ▸ (abs_im_le_complexAbs w).trans hmaj) hsum_mem⟩

/-- The principal complex order ideal generated by `z : BanachLatticeComplexification X`, consisting
of all `w` with `complexAbs w ≤ r • complexAbs z` for some `r ≥ 0`. -/
def complexOrderIdeal
    (z : BanachLatticeComplexification X) : Submodule ℂ (BanachLatticeComplexification X) where
  carrier := {w | ∃ r : ℝ, 0 ≤ r ∧ complexAbs w ≤ r • complexAbs z}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ ↦
    ⟨r₁ + r₂, add_nonneg hr₁ hr₂,
      (complexAbs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (add_smul r₁ r₂ _).symm)⟩
  smul_mem' := fun c _ ⟨r, hr, h⟩ ↦
    ⟨‖c‖ * r, mul_nonneg (norm_nonneg c) hr, by
      rw [complexAbs_smul, mul_smul]
      exact smul_le_smul_of_nonneg_left h (norm_nonneg c)⟩

theorem complexOrderIdeal_def (z : BanachLatticeComplexification X) :
    (complexOrderIdeal z : Set (BanachLatticeComplexification X)) =
      {w | ∃ r : ℝ, 0 ≤ r ∧ complexAbs w ≤ r • complexAbs z} := by rfl

@[simp, grind =]
theorem mem_complexOrderIdeal_iff {z w : BanachLatticeComplexification X} :
    w ∈ complexOrderIdeal z ↔ ∃ r : ℝ, 0 ≤ r ∧ complexAbs w ≤ r • complexAbs z := by rfl

/-- Every element belongs to the principal complex order ideal it generates. -/
theorem mem_complexOrderIdeal_self (z : BanachLatticeComplexification X) :
    z ∈ complexOrderIdeal z :=
  ⟨1, zero_le_one, by simp⟩

/-- Every principal complex order ideal `complexOrderIdeal z` is solid. -/
theorem isComplexOrderIdeal_complexOrderIdeal (z : BanachLatticeComplexification X) :
    IsComplexOrderIdeal (complexOrderIdeal z) :=
  fun _ _ ⟨r, hr, h⟩ hle ↦ ⟨r, hr, hle.trans h⟩

/-- The complex disjoint complement `B^d` of a `ℂ`-subspace `B` in
`BanachLatticeComplexification X`, consisting of all `z` whose modulus is disjoint from `complexAbs
w` for every `w ∈ B`. -/
def complexDisjointComplement
    (B : Submodule ℂ (BanachLatticeComplexification X)) :
    Submodule ℂ (BanachLatticeComplexification X) where
  carrier := {z | ∀ w ∈ B, VectorLattice.Disjoint (complexAbs w) (complexAbs z)}
  zero_mem' w _ := by rw [complexAbs_zero]; exact VectorLattice.disjoint_zero_right _
  add_mem' hz₁ hz₂ w hw :=
    VectorLattice.disjoint_of_abs_le_right
      ((abs_of_nonneg (complexAbs_nonneg _)).trans_le
        ((complexAbs_add_le _ _).trans (le_abs_self _)))
      (VectorLattice.disjoint_add_right (hz₁ w hw) (hz₂ w hw))
  smul_mem' c _ hz w hw := by
    rw [complexAbs_smul]
    exact VectorLattice.disjoint_smul_right ‖c‖ (hz w hw)

theorem complexDisjointComplement_def (B : Submodule ℂ (BanachLatticeComplexification X)) :
    (complexDisjointComplement B : Set (BanachLatticeComplexification X)) =
      {z | ∀ w ∈ B, VectorLattice.Disjoint (complexAbs w) (complexAbs z)} := by rfl

@[simp, grind =]
theorem mem_complexDisjointComplement_iff
    {B : Submodule ℂ (BanachLatticeComplexification X)} {z : BanachLatticeComplexification X} :
    z ∈ complexDisjointComplement B ↔
      ∀ w ∈ B, VectorLattice.Disjoint (complexAbs w) (complexAbs z) := by rfl

/-- Every complex disjoint complement `complexDisjointComplement B` is a complex order ideal. -/
theorem isComplexOrderIdeal_complexDisjointComplement
    (B : Submodule ℂ (BanachLatticeComplexification X)) :
    IsComplexOrderIdeal (complexDisjointComplement B) :=
  fun _ _ hz hle u hu ↦
    VectorLattice.disjoint_of_abs_le_right
      ((abs_of_nonneg (complexAbs_nonneg _)).trans_le (hle.trans (le_abs_self _)))
      (mem_complexDisjointComplement_iff.mp hz u hu)

end ComplexOrderIdeals

/-! ### Section 2: The Complex Principal-Unit Ideal and Ambient-Norm Equality -/

section ComplexUnitIdeal
variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsLatticeOrderedRing A]

section NonnegOne
variable [h1 : IsNonnegElem (1 : A)]

omit [IsLatticeOrderedRing A] in
/-- When `0 ≤ (1 : A)`, the complex modulus of `1 : BanachLatticeComplexification A` is `1`. -/
theorem complexAbs_one_of_nonneg :
    complexAbs (1 : BanachLatticeComplexification A) = 1 := by
  rw [← ofReal_one, complexAbs_ofReal, abs_of_nonneg h1.nonneg]

omit [IsLatticeOrderedRing A] in
/-- **Coordinate Characterization of `(A_ℂ)_1`**: `z ∈ complexOrderIdeal 1` if and only if both
`z.re` and `z.im` belong to `orderUnitSubmodule (1 : A)`, i.e. `(A_ℂ)_1 = (A_1)_ℂ`. -/
@[grind =]
theorem mem_complexOrderIdeal_one_iff {z : BanachLatticeComplexification A} :
    z ∈ complexOrderIdeal 1 ↔
      z.re ∈ orderUnitSubmodule (1 : A) ∧ z.im ∈ orderUnitSubmodule (1 : A) := by
  rw [mem_complexOrderIdeal_iff, complexAbs_one_of_nonneg]
  refine ⟨fun ⟨r, hr, h⟩ ↦ ⟨⟨r, hr, (abs_re_le_complexAbs z).trans h⟩,
    ⟨r, hr, (abs_im_le_complexAbs z).trans h⟩⟩,
    fun ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩ ↦ ⟨r₁ + r₂, add_nonneg hr₁ hr₂,
      (complexAbs_le_abs_re_add_abs_im z).trans
        ((add_le_add h₁ h₂).trans_eq (add_smul r₁ r₂ _).symm)⟩⟩

omit [IsLatticeOrderedRing A] in
/-- The real slice of `complexOrderIdeal (1 : BanachLatticeComplexification A)` is
`orderUnitSubmodule (1 : A)`. -/
@[simp]
theorem realPartOrderIdeal_complexOrderIdeal_one :
    realPartOrderIdeal (complexOrderIdeal (1 : BanachLatticeComplexification A)) =
      orderUnitSubmodule (1 : A) := by
  ext x
  simp [mem_realPartOrderIdeal_iff, complexAbs_one_of_nonneg, mem_orderUnitSubmodule_iff]

/-- Canonical unital `ℂ`-algebra embedding of `BanachLatticeComplexification (OrderUnitIdeal (1 :
A))` into `BanachLatticeComplexification A` with range `complexOrderIdeal 1`. -/
def embedOrderUnitIdeal :
    BanachLatticeComplexification (OrderUnitIdeal (1 : A)) →ₐ[ℂ]
      BanachLatticeComplexification A where
  toFun z := ⟨z.re.val, z.im.val⟩
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl
  map_zero' := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  commutes' c := by
    rw [algebraMap_apply, algebraMap_apply]
    ext <;> rfl

theorem embedOrderUnitIdeal_def
    (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :
    embedOrderUnitIdeal z = ⟨z.re.val, z.im.val⟩ := by rfl

@[simp, grind =]
theorem embedOrderUnitIdeal_re (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :
    (embedOrderUnitIdeal z).re = z.re.val := by rfl

@[simp, grind =]
theorem embedOrderUnitIdeal_im (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :
    (embedOrderUnitIdeal z).im = z.im.val := by rfl

@[simp, grind =]
theorem embedOrderUnitIdeal_ofReal (x : OrderUnitIdeal (1 : A)) :
    embedOrderUnitIdeal (ofReal x) = ofReal x.val := by
  ext <;> rfl

/-- `embedOrderUnitIdeal` is injective. -/
theorem embedOrderUnitIdeal_injective :
    Function.Injective (embedOrderUnitIdeal (A := A)) :=
  fun _ _ h ↦ BanachLatticeComplexification.ext
    (OrderUnitIdeal.ext (congrArg re h)) (OrderUnitIdeal.ext (congrArg im h))

/-- The range of `embedOrderUnitIdeal` equals `complexOrderIdeal 1`. -/
theorem range_embedOrderUnitIdeal :
    Set.range (embedOrderUnitIdeal (A := A)) =
      (complexOrderIdeal (1 : BanachLatticeComplexification A) : Set _) := by
  ext z
  simp only [Set.mem_range, SetLike.mem_coe, mem_complexOrderIdeal_one_iff]
  exact ⟨by rintro ⟨w, rfl⟩; exact ⟨w.re.2, w.im.2⟩,
    fun ⟨hre, him⟩ ↦ ⟨⟨⟨z.re, hre⟩, ⟨z.im, him⟩⟩, rfl⟩⟩

private noncomputable def orderUnitValCLM : OrderUnitIdeal (1 : A) →L[ℝ] A :=
  LinearMap.mkContinuous
    { toFun := OrderUnitIdeal.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖(1 : A)‖ fun x ↦ by
      rw [_root_.mul_comm]
      exact OrderUnitIdeal.norm_val_le x

/-- `embedOrderUnitIdeal` preserves the complex modulus:
`complexAbs (embedOrderUnitIdeal z) = (complexAbs z).val`. -/
@[simp, grind =]
theorem complexAbs_embedOrderUnitIdeal
    (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :
    complexAbs (embedOrderUnitIdeal z) = (complexAbs z).val := by
  have heq : embedOrderUnitIdeal z = complexify (orderUnitValCLM (A := A)) z := rfl
  rw [heq]
  exact complexAbs_complexify_of_map_sup (orderUnitValCLM (A := A)) (fun _ _ ↦ rfl) z

omit [IsLatticeOrderedRing A] in
/-- Coordinate characterization of the complex disjoint complement of `complexOrderIdeal 1`. -/
theorem mem_complexDisjointComplement_one_iff {z : BanachLatticeComplexification A} :
    z ∈ complexDisjointComplement (complexOrderIdeal 1) ↔
      z.re ∈ VectorLattice.disjointComplement (orderUnitSubmodule (1 : A) : Set A) ∧
        z.im ∈ VectorLattice.disjointComplement (orderUnitSubmodule (1 : A) : Set A) := by
  rw [mem_complexDisjointComplement_iff]
  refine ⟨fun hz ↦ ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, fun ⟨hre, him⟩ w hw ↦ ?_⟩
  · have hmem : ofReal u ∈ complexOrderIdeal 1 := by
      rw [mem_complexOrderIdeal_one_iff]
      exact ⟨hu, (orderUnitSubmodule 1).zero_mem⟩
    have hd := hz (ofReal u) hmem
    rw [complexAbs_ofReal] at hd
    exact VectorLattice.disjoint_abs_right.mp
      (VectorLattice.disjoint_of_abs_le_left ((abs_re_le_complexAbs z).trans (le_abs_self _))
        hd.symm)
  · have hmem : ofReal u ∈ complexOrderIdeal 1 := by
      rw [mem_complexOrderIdeal_one_iff]
      exact ⟨hu, (orderUnitSubmodule 1).zero_mem⟩
    have hd := hz (ofReal u) hmem
    rw [complexAbs_ofReal] at hd
    exact VectorLattice.disjoint_abs_right.mp
      (VectorLattice.disjoint_of_abs_le_left ((abs_im_le_complexAbs z).trans (le_abs_self _))
        hd.symm)
  · obtain ⟨r, hr, hw_le⟩ := mem_complexOrderIdeal_iff.mp hw
    rw [complexAbs_one_of_nonneg] at hw_le
    have hw_mem : complexAbs w ∈ orderUnitSubmodule (1 : A) :=
      ⟨r, hr, (abs_of_nonneg (complexAbs_nonneg w)).trans_le hw_le⟩
    have hd_re : VectorLattice.Disjoint (complexAbs w) |z.re| :=
      VectorLattice.disjoint_abs_right.mpr (hre (complexAbs w) hw_mem).symm
    have hd_im : VectorLattice.Disjoint (complexAbs w) |z.im| :=
      VectorLattice.disjoint_abs_right.mpr (him (complexAbs w) hw_mem).symm
    exact VectorLattice.disjoint_of_abs_le_right
      ((abs_of_nonneg (complexAbs_nonneg z)).trans_le
        ((complexAbs_le_abs_re_add_abs_im z).trans (le_abs_self _)))
      (VectorLattice.disjoint_add_right hd_re hd_im)

/-- Complexified band projection onto `complexOrderIdeal (1 : BanachLatticeComplexification A)`. -/
noncomputable def complexUnitBandProj :
    BanachLatticeComplexification A →L[ℂ] BanachLatticeComplexification A :=
  complexify (VectorLattice.bandProjCLM (orderUnitSubmodule (1 : A))
    BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one)

theorem complexUnitBandProj_def :
    complexUnitBandProj (A := A) =
      complexify (VectorLattice.bandProjCLM (orderUnitSubmodule (1 : A))
        BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one) := by rfl

@[simp, grind =]
theorem complexUnitBandProj_re (z : BanachLatticeComplexification A) :
    (complexUnitBandProj z).re =
      VectorLattice.bandProj (orderUnitSubmodule (1 : A))
        BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one z.re := by rfl

@[simp, grind =]
theorem complexUnitBandProj_im (z : BanachLatticeComplexification A) :
    (complexUnitBandProj z).im =
      VectorLattice.bandProj (orderUnitSubmodule (1 : A))
        BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one z.im := by rfl

/-- `complexUnitBandProj` is an idempotent continuous `ℂ`-linear projection. -/
theorem complexUnitBandProj_idem :
    complexUnitBandProj (A := A) * complexUnitBandProj = complexUnitBandProj := by
  ext z <;> simp

/-- Every image of `complexUnitBandProj` belongs to `complexOrderIdeal 1`. -/
theorem complexUnitBandProj_mem (z : BanachLatticeComplexification A) :
    complexUnitBandProj z ∈ complexOrderIdeal 1 :=
  mem_complexOrderIdeal_one_iff.mpr
    ⟨VectorLattice.bandProj_mem _ BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one z.re,
     VectorLattice.bandProj_mem _ BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one z.im⟩

/-- For every `z`, `z - complexUnitBandProj z` belongs to
`complexDisjointComplement (complexOrderIdeal 1)`. -/
theorem sub_complexUnitBandProj_mem (z : BanachLatticeComplexification A) :
    z - complexUnitBandProj z ∈ complexDisjointComplement (complexOrderIdeal 1) :=
  mem_complexDisjointComplement_one_iff.mpr
    ⟨VectorLattice.sub_bandProj_mem_disjointComplement _
       BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one z.re,
     VectorLattice.sub_bandProj_mem_disjointComplement _
       BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one z.im⟩

/-- The range of `complexUnitBandProj` is `complexOrderIdeal 1`. -/
theorem range_complexUnitBandProj :
    LinearMap.range (complexUnitBandProj (A := A)).toLinearMap = complexOrderIdeal 1 := by
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨z, rfl⟩; exact complexUnitBandProj_mem z
  · obtain ⟨hre, him⟩ := mem_complexOrderIdeal_one_iff.mp hz
    refine ⟨z, BanachLatticeComplexification.ext ?_ ?_⟩
    · exact (VectorLattice.bandProj_eq_self_iff
        BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one).mpr hre
    · exact (VectorLattice.bandProj_eq_self_iff
        BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one).mpr him

/-- The kernel of `complexUnitBandProj` is `complexDisjointComplement (complexOrderIdeal 1)`. -/
theorem ker_complexUnitBandProj :
    LinearMap.ker (complexUnitBandProj (A := A)).toLinearMap =
      complexDisjointComplement (complexOrderIdeal 1) := by
  ext z
  rw [LinearMap.mem_ker, mem_complexDisjointComplement_one_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨hre, him⟩ ↦ BanachLatticeComplexification.ext ?_ ?_⟩
  · exact ⟨(VectorLattice.bandProj_eq_zero_iff
        BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one).mp (congrArg re h0),
      (VectorLattice.bandProj_eq_zero_iff
        BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one).mp (congrArg im h0)⟩
  · exact (VectorLattice.bandProj_eq_zero_iff
      BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one).mpr hre
  · exact (VectorLattice.bandProj_eq_zero_iff
      BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one).mpr him

/-- **Complex Projection-Band Decomposition**: `A_ℂ = (A_ℂ)_1 ⊕ ((A_ℂ)_1)^d` as complementary
`ℂ`-subspaces. -/
theorem isCompl_complexOrderIdeal_one :
    IsCompl (complexOrderIdeal (1 : BanachLatticeComplexification A))
      (complexDisjointComplement (complexOrderIdeal 1)) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun z ⟨hz₁, hz₂⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩
  · rw [Submodule.mem_bot, ← complexAbs_eq_zero_iff]
    exact VectorLattice.disjoint_self_iff.mp
      (mem_complexDisjointComplement_iff.mp hz₂ z hz₁)
  · have hsplit : z = complexUnitBandProj z + (z - complexUnitBandProj z) :=
      (add_sub_cancel _ _).symm
    rw [hsplit]
    exact Submodule.add_mem_sup (complexUnitBandProj_mem z) (sub_complexUnitBandProj_mem z)

private lemma star_mul_eq_aux {R : Type*} [Ring R] (z w : BanachLatticeComplexification R) :
    star (z * w) = star z * star w := by
  ext <;> simp [add_comm]

private lemma star_one_eq_aux {R : Type*} [Ring R] :
    star (1 : BanachLatticeComplexification R) = 1 := by
  ext <;> simp

private lemma isUnit_ofReal_iff_aux {R : Type*} [Ring R] [Module ℝ R] {a : R} :
    IsUnit (ofReal a : BanachLatticeComplexification R) ↔ IsUnit a := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmul : a * (↑u⁻¹ : BanachLatticeComplexification R).re = 1 := by
      have h := congrArg re (hu ▸ u.mul_inv); simpa using h
    have hinv : (↑u⁻¹ : BanachLatticeComplexification R).re * a = 1 := by
      have h := congrArg re (hu ▸ u.inv_mul); simpa using h
    exact ⟨⟨a, (↑u⁻¹ : BanachLatticeComplexification R).re, hmul, hinv⟩, rfl⟩
  · subst hu
    refine ⟨⟨ofReal (u : R), ofReal (↑u⁻¹ : R), ?_, ?_⟩, rfl⟩
    · rw [← ofReal_mul, Units.mul_inv, ofReal_one]
    · rw [← ofReal_mul, Units.inv_mul, ofReal_one]

/-- **Inverse-Closedness of `embedOrderUnitIdeal`**: `embedOrderUnitIdeal z` is invertible in
`BanachLatticeComplexification A` if and only if `z` is invertible in
`BanachLatticeComplexification (OrderUnitIdeal (1 : A))`. -/
theorem isUnit_embedOrderUnitIdeal_iff
    {z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))} :
    IsUnit (embedOrderUnitIdeal z) ↔ IsUnit z := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hz ↦ hz.map embedOrderUnitIdeal⟩
  have hstar_unit : IsUnit (star (u : BanachLatticeComplexification A)) := by
    refine ⟨⟨star (u : BanachLatticeComplexification A),
      star (↑u⁻¹ : BanachLatticeComplexification A), ?_, ?_⟩, rfl⟩
    · rw [← star_mul_eq_aux, Units.mul_inv, star_one_eq_aux]
    · rw [← star_mul_eq_aux, Units.inv_mul, star_one_eq_aux]
  let d : OrderUnitIdeal (1 : A) := z.re * z.re + z.im * z.im
  have hstar_z : star z * z = ofReal d := by
    ext
    · simp [d, sub_neg_eq_add]
    · simp [d, _root_.mul_comm, neg_add_cancel]
  have hstar_map : embedOrderUnitIdeal (star z) = star (embedOrderUnitIdeal z) := by
    ext <;> rfl
  have hd_val_unit : IsUnit (ofReal d.val : BanachLatticeComplexification A) := by
    rw [← embedOrderUnitIdeal_ofReal, ← hstar_z, map_mul, hstar_map, ← hu]
    exact hstar_unit.mul u.isUnit
  have hd_unit : IsUnit (ofReal d : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :=
    isUnit_ofReal_iff_aux.mpr
      (OrderUnitIdeal.isUnit_iff_isUnit_val.mpr (isUnit_ofReal_iff_aux.mp hd_val_unit))
  rw [← hstar_z] at hd_unit
  exact isUnit_of_mul_isUnit_right hd_unit

/-- **Inverse-Closedness of `complexOrderIdeal 1`**: if `(u : BanachLatticeComplexification A)`
belongs to `complexOrderIdeal 1`, then `(↑u⁻¹ : BanachLatticeComplexification A)` also belongs to
`complexOrderIdeal 1`. -/
theorem inv_mem_complexOrderIdeal_one (u : (BanachLatticeComplexification A)ˣ)
    (hu : (u : BanachLatticeComplexification A) ∈ complexOrderIdeal 1) :
    (↑u⁻¹ : BanachLatticeComplexification A) ∈ complexOrderIdeal 1 := by
  obtain ⟨hre, him⟩ := mem_complexOrderIdeal_one_iff.mp hu
  let z : BanachLatticeComplexification (OrderUnitIdeal (1 : A)) :=
    ⟨⟨u.1.re, hre⟩, ⟨u.1.im, him⟩⟩
  have hz : embedOrderUnitIdeal z = u.1 := by ext <;> rfl
  have hz_unit : IsUnit z := isUnit_embedOrderUnitIdeal_iff.mp (hz.symm ▸ u.isUnit)
  obtain ⟨v, hv⟩ := hz_unit
  rw [← hv] at hz
  have heq : (↑u⁻¹ : BanachLatticeComplexification A) = embedOrderUnitIdeal ↑v⁻¹ := by
    calc (↑u⁻¹ : BanachLatticeComplexification A)
        = ↑u⁻¹ * (embedOrderUnitIdeal v * embedOrderUnitIdeal ↑v⁻¹) := by
          rw [← map_mul, v.mul_inv, map_one, mul_one]
      _ = (↑u⁻¹ * (u : BanachLatticeComplexification A)) * embedOrderUnitIdeal ↑v⁻¹ := by
          rw [hz, mul_assoc]
      _ = embedOrderUnitIdeal ↑v⁻¹ := by rw [u.inv_mul, one_mul]
  rw [heq, mem_complexOrderIdeal_one_iff]
  exact ⟨(↑v⁻¹ : BanachLatticeComplexification (OrderUnitIdeal (1 : A))).re.2,
    (↑v⁻¹ : BanachLatticeComplexification (OrderUnitIdeal (1 : A))).im.2⟩

/-- **Spectral Invariance of `embedOrderUnitIdeal`**: the complex spectrum of `embedOrderUnitIdeal
z` in `BanachLatticeComplexification A` coincides with the spectrum of `z` in
`BanachLatticeComplexification (OrderUnitIdeal (1 : A))`. -/
@[simp]
theorem spectrum_embedOrderUnitIdeal
    (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :
    spectrum ℂ (embedOrderUnitIdeal z) = spectrum ℂ z := by
  ext μ
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, ← embedOrderUnitIdeal.commutes μ,
    ← map_sub]
  exact isUnit_embedOrderUnitIdeal_iff

private def complexifyAlgEquivOrderUnit {B C : Type*} [Ring B] [Algebra ℝ B] [Ring C] [Algebra ℝ C]
    (Ψ : B ≃ₐ[ℝ] C) :
    BanachLatticeComplexification B ≃ₐ[ℂ] BanachLatticeComplexification C where
  toFun z := ⟨Ψ z.re, Ψ z.im⟩
  invFun w := ⟨Ψ.symm w.re, Ψ.symm w.im⟩
  left_inv z := by ext <;> simp
  right_inv w := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  commutes' c := by
    rw [algebraMap_apply, algebraMap_apply]
    ext <;> simp

private def continuousMapComplexAlgEquivOfCompact (K : Type u) [TopologicalSpace K] :
    BanachLatticeComplexification C(K, ℝ) ≃ₐ[ℂ] C(K, ℂ) where
  toFun z := ⟨fun t ↦ ⟨z.re t, z.im t⟩,
    ((Complex.continuous_ofReal.comp z.re.continuous).add
      ((Complex.continuous_ofReal.comp z.im.continuous).mul continuous_const)).congr
      fun t ↦ (Complex.mk_eq_add_mul_I (z.re t) (z.im t)).symm⟩
  invFun F := ⟨⟨fun t ↦ (F t).re, Complex.continuous_re.comp F.continuous⟩,
    ⟨fun t ↦ (F t).im, Complex.continuous_im.comp F.continuous⟩⟩
  left_inv _ := by ext t <;> rfl
  right_inv _ := by ext t; rfl
  map_mul' _ _ := by ext t; apply Complex.ext <;> simp
  map_add' _ _ := by ext t; apply Complex.ext <;> simp
  commutes' _ := by
    rw [algebraMap_apply, Algebra.algebraMap_eq_smul_one]
    ext t; apply Complex.ext <;> simp

private lemma exists_algEquiv_continuousMap_orderUnitIdeal_aux
    {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (Ψ : OrderUnitIdeal (1 : A) ≃ₐ[ℝ] C(K, ℝ))
    (hΨnorm : ∀ x : OrderUnitIdeal (1 : A), ‖Ψ x‖ = ‖x‖)
    (hΨsup : ∀ x y : OrderUnitIdeal (1 : A), Ψ (x ⊔ y) = Ψ x ⊔ Ψ y) :
    ∃ Φ : BanachLatticeComplexification (OrderUnitIdeal (1 : A)) ≃ₐ[ℂ] C(K, ℂ),
      (∀ z : BanachLatticeComplexification (OrderUnitIdeal (1 : A)), ‖Φ z‖ = ‖z‖) ∧
      (∀ (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) (t : K),
        Φ (ofReal (complexAbs z)) t = (‖Φ z t‖ : ℂ)) := by
  let Φ : BanachLatticeComplexification (OrderUnitIdeal (1 : A)) ≃ₐ[ℂ] C(K, ℂ) :=
    (complexifyAlgEquivOrderUnit Ψ).trans (continuousMapComplexAlgEquivOfCompact K)
  have hpt : ∀ (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) (t : K),
      Ψ (complexAbs z) t = ‖Φ z t‖ := fun z t ↦ by
    let evalPsi : OrderUnitIdeal (1 : A) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ Ψ x t
          map_add' := fun x y ↦ by simp
          map_smul' := fun r x ↦ by simp }
        1 fun x ↦ by
          rw [one_mul, ← hΨnorm x]
          exact ContinuousMap.norm_coe_le_norm (Ψ x) t
    have heval_sup : ∀ a b : OrderUnitIdeal (1 : A), evalPsi (a ⊔ b) = evalPsi a ⊔ evalPsi b :=
      fun a b ↦ by change Ψ (a ⊔ b) t = max (Ψ a t) (Ψ b t); rw [hΨsup]; rfl
    have hc := complexAbs_complexify_of_map_sup evalPsi heval_sup z
    have heq :
        complexify evalPsi z = (⟨Ψ z.re t, Ψ z.im t⟩ : BanachLatticeComplexification ℝ) := rfl
    rw [heq, complexAbs_eq_norm_equivComplex] at hc
    exact hc.symm
  refine ⟨Φ, fun z ↦ ?_, fun z t ↦ ?_⟩
  · rw [norm_def, ← hΨnorm (complexAbs z)]
    refine le_antisymm
      ((ContinuousMap.norm_le (Φ z) (norm_nonneg _)).mpr fun t ↦ ?_)
      ((ContinuousMap.norm_le (Ψ (complexAbs z)) (norm_nonneg _)).mpr fun t ↦ ?_)
    · rw [← hpt z t]
      exact (le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm _ t))
    · rw [Real.norm_eq_abs, hpt z t, abs_of_nonneg (norm_nonneg _)]
      exact ContinuousMap.norm_coe_le_norm (Φ z) t
  · change (⟨Ψ (complexAbs z) t, (Ψ 0 : C(K, ℝ)) t⟩ : ℂ) = (‖Φ z t‖ : ℂ)
    rw [map_zero, ContinuousMap.zero_apply, hpt z t]
    rfl

/-- **Complex Principal-Unit Ideal Representation**: when `A` is nontrivial,
`BanachLatticeComplexification (OrderUnitIdeal (1 : A))` is isometrically `ℂ`-algebra and
complex-modulus isomorphic to `C(K, ℂ)` for a nonempty compact Hausdorff space `K`. -/
theorem exists_algEquiv_continuousMap_orderUnitIdeal [Nontrivial A] :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (_ : Nonempty K)
      (Φ : BanachLatticeComplexification (OrderUnitIdeal (1 : A)) ≃ₐ[ℂ] C(K, ℂ)),
      (∀ z : BanachLatticeComplexification (OrderUnitIdeal (1 : A)), ‖Φ z‖ = ‖z‖) ∧
      (∀ (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) (t : K),
        Φ (ofReal (complexAbs z)) t = (‖Φ z t‖ : ℂ)) := by
  obtain ⟨K, tK, cK, hK, neK, Ψ, hΨnorm, hΨsup, _⟩ :=
    OrderUnitIdeal.exists_algEquiv_continuousMap (A := A)
  obtain ⟨Φ, hΦnorm, hΦabs⟩ :=
    @exists_algEquiv_continuousMap_orderUnitIdeal_aux A _ _ _ _ _ _ _ _ _ K tK cK Ψ hΨnorm hΨsup
  exact ⟨K, tK, cK, hK, neK, Φ, hΦnorm, hΦabs⟩

private lemma spectrum_continuousMap_eq_range {K : Type u} [TopologicalSpace K]
    (F : C(K, ℂ)) : spectrum ℂ F = Set.range F := by
  ext μ
  rw [spectrum.mem_iff]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra hrange
    have hne : ∀ t : K, (algebraMap ℂ C(K, ℂ) μ - F) t ≠ 0 := fun t h0 ↦
      hrange ⟨t, (sub_eq_zero.mp (by simpa [Algebra.algebraMap_eq_smul_one] using h0)).symm⟩
    let G : C(K, ℂ) := algebraMap ℂ C(K, ℂ) μ - F
    let Ginv : C(K, ℂ) := ⟨fun t ↦ (G t)⁻¹, G.continuous.inv₀ hne⟩
    exact hnot ⟨⟨G, Ginv, by ext t; exact mul_inv_cancel₀ (hne t),
      by ext t; exact inv_mul_cancel₀ (hne t)⟩, rfl⟩
  · rintro ⟨t₀, rfl⟩ ⟨u, hu⟩
    have h0 : (u : C(K, ℂ)) t₀ = 0 := by
      rw [hu, Algebra.algebraMap_eq_smul_one]; simp
    have hm := congrArg (fun H : C(K, ℂ) ↦ H t₀) u.mul_inv
    rw [ContinuousMap.mul_apply, h0, zero_mul, ContinuousMap.one_apply] at hm
    exact one_ne_zero hm.symm

private lemma ofReal_norm_eq_spectralRadius_of_algEquiv_continuousMap {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (Φ : BanachLatticeComplexification (OrderUnitIdeal (1 : A)) ≃ₐ[ℂ] C(K, ℂ))
    (hΦnorm : ∀ w, ‖Φ w‖ = ‖w‖)
    (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :
    ENNReal.ofReal ‖z‖ = spectralRadius ℂ z := by
  set F : C(K, ℂ) := Φ z
  have hsr_eq : spectralRadius ℂ z = spectralRadius ℂ F := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, AlgEquiv.spectrum_eq Φ z]
  rw [← hΦnorm z, hsr_eq, spectralRadius_eq_of_unital, spectrum_continuousMap_eq_range F]
  refine le_antisymm ?_ ?_
  · obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn
      Set.univ_nonempty (continuous_norm.comp F.continuous).continuousOn
    have hmax : ‖F‖ ≤ ‖F t₀‖ :=
      (ContinuousMap.norm_le F (norm_nonneg (F t₀))).mpr fun t ↦ ht₀ (Set.mem_univ t)
    have hmem : F t₀ ∈ Set.range F := ⟨t₀, rfl⟩
    calc ENNReal.ofReal ‖F‖ ≤ ENNReal.ofReal ‖F t₀‖ := ENNReal.ofReal_le_ofReal hmax
      _ = (‖F t₀‖₊ : ℝ≥0∞) := by rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      _ ≤ ⨆ μ ∈ Set.range F, (‖μ‖₊ : ℝ≥0∞) := le_biSup (fun μ ↦ (‖μ‖₊ : ℝ≥0∞)) hmem
  · refine iSup₂_le ?_
    rintro μ ⟨t, rfl⟩
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm F t)

/-- **Spectral Radius Equals Norm on `BanachLatticeComplexification (OrderUnitIdeal (1 : A))`**:
every `z` satisfies `ENNReal.ofReal ‖z‖ = spectralRadius ℂ z`. -/
theorem ofReal_norm_eq_spectralRadius_orderUnitIdeal
    (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :
    ENNReal.ofReal ‖z‖ = spectralRadius ℂ z := by
  rcases subsingleton_or_nontrivial A with hSub | hNontriv
  · have hSubO : Subsingleton (OrderUnitIdeal (1 : A)) :=
      ⟨fun x y ↦ OrderUnitIdeal.ext (Subsingleton.elim _ _)⟩
    have hSubC : Subsingleton (BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :=
      ⟨fun u v ↦ BanachLatticeComplexification.ext
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    have hz0 : z = 0 := Subsingleton.elim z 0
    rw [hz0, norm_zero, ENNReal.ofReal_zero, spectrum.spectralRadius_zero]
  · obtain ⟨K, tK, cK, _, neK, Φ, hΦnorm, _⟩ :=
      exists_algEquiv_continuousMap_orderUnitIdeal (A := A)
    exact @ofReal_norm_eq_spectralRadius_of_algEquiv_continuousMap A _ _ _ _ _ _ _ _ _
      K tK cK neK Φ hΦnorm z

end NonnegOne

section NormOne
variable [NormOneClass A]

/-- **Complex Principal-Unit Ideal Isometry Theorem**: in any unital real Banach lattice algebra
`A` with `‖(1 : A)‖ = 1`, `embedOrderUnitIdeal` is a linear and multiplicative isometry
(`‖embedOrderUnitIdeal z‖ = ‖z‖`), so the order-unit gauge norm on `(A_1)_ℂ` coincides identically
with the ambient complex Banach lattice norm of `A_ℂ`. -/
@[simp]
theorem norm_embedOrderUnitIdeal
    (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :
    ‖embedOrderUnitIdeal z‖ = ‖z‖ := by
  refine le_antisymm ?_ ?_
  · rw [norm_def, complexAbs_embedOrderUnitIdeal]
    calc ‖(complexAbs z).val‖ ≤ ‖complexAbs z‖ * ‖(1 : A)‖ :=
          OrderUnitIdeal.norm_val_le (complexAbs z)
      _ = ‖z‖ := by rw [norm_one, mul_one, ← norm_def]
  · have hsr_eq : spectralRadius ℂ z = spectralRadius ℂ (embedOrderUnitIdeal z) := by
      rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_embedOrderUnitIdeal]
    have hsr_le : spectralRadius ℂ (embedOrderUnitIdeal z) ≤
        ENNReal.ofReal ‖embedOrderUnitIdeal z‖ := by
      calc spectralRadius ℂ (embedOrderUnitIdeal z)
          ≤ (‖embedOrderUnitIdeal z‖₊ : ℝ≥0∞) := spectralRadius_le_nnNorm _
        _ = ENNReal.ofReal ‖embedOrderUnitIdeal z‖ := by
          rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    have hle : ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal ‖embedOrderUnitIdeal z‖ := by
      rw [ofReal_norm_eq_spectralRadius_orderUnitIdeal, hsr_eq]
      exact hsr_le
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hle

/-- Every element in `(A_ℂ)_1` has complex Banach lattice norm equal to its spectral radius in
`A_ℂ`. -/
theorem ofReal_norm_eq_spectralRadius_embedOrderUnitIdeal
    (z : BanachLatticeComplexification (OrderUnitIdeal (1 : A))) :
    ENNReal.ofReal ‖embedOrderUnitIdeal z‖ = spectralRadius ℂ (embedOrderUnitIdeal z) := by
  rw [norm_embedOrderUnitIdeal, ofReal_norm_eq_spectralRadius_orderUnitIdeal,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_embedOrderUnitIdeal]

end NormOne
end ComplexUnitIdeal
end BanachLatticeAlgebra.BanachLatticeComplexification

namespace BanachLatticeAlgebra.OrderUnitIdeal
section AmbientNormEquality
variable {A : Type u} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsLatticeOrderedRing A]

/-- **Ambient-Norm Equality on `OrderUnitIdeal (1 : A)`**: in any unital real Banach lattice algebra
`A` with `‖(1 : A)‖ = 1`, the ambient norm `‖(x.val : A)‖` equals the order-unit gauge norm `‖x‖`
for every `x : OrderUnitIdeal (1 : A)`. -/
@[simp, grind =]
theorem norm_val_eq_norm (x : OrderUnitIdeal (1 : A)) :
    ‖(x.val : A)‖ = ‖x‖ := by
  have h := BanachLatticeComplexification.norm_embedOrderUnitIdeal (A := A)
    (BanachLatticeComplexification.ofReal x)
  rwa [BanachLatticeComplexification.embedOrderUnitIdeal_ofReal,
    BanachLatticeComplexification.norm_ofReal,
    BanachLatticeComplexification.norm_ofReal] at h

/-- **Upgraded Principal-Unit Ideal Representation**: in any unital real Banach lattice algebra `A`
with `‖(1 : A)‖ = 1`, `OrderUnitIdeal (1 : A)` is lattice- and `ℝ`-algebra isomorphic to `C(K, ℝ)`
for a nonempty compact Hausdorff space `K` via a map that is isometric for the ambient norm of `A`
(`‖Ψ x‖ = ‖(x.val : A)‖`). -/
theorem exists_algEquiv_continuousMap_norm_val :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (_ : Nonempty K)
      (Ψ : OrderUnitIdeal (1 : A) ≃ₐ[ℝ] C(K, ℝ)),
      (∀ x : OrderUnitIdeal (1 : A), ‖Ψ x‖ = ‖(x.val : A)‖) ∧
      (∀ x y : OrderUnitIdeal (1 : A), Ψ (x ⊔ y) = Ψ x ⊔ Ψ y) ∧
      (∀ x y : OrderUnitIdeal (1 : A), Ψ (x ⊓ y) = Ψ x ⊓ Ψ y) := by
  have h1_ne : (1 : A) ≠ 0 := fun h0 ↦ by
    have h := norm_one (α := A); rw [h0, norm_zero] at h; norm_num at h
  let _ : Nontrivial A := ⟨⟨1, 0, h1_ne⟩⟩
  obtain ⟨K, tK, cK, hK, neK, Ψ, hΨnorm, hΨsup, hΨinf⟩ :=
    exists_algEquiv_continuousMap (A := A)
  exact ⟨K, tK, cK, hK, neK, Ψ, fun x ↦ (hΨnorm x).trans (norm_val_eq_norm x).symm,
    hΨsup, hΨinf⟩

end AmbientNormEquality
end BanachLatticeAlgebra.OrderUnitIdeal

/-! ### Section 3: Wickstead's Isometric Representation Conjecture and Unconditional Cases -/

namespace BanachLatticeAlgebra

/-- A real normed lattice ring `A : Type u` (in particular any real Banach lattice algebra) admits
an *isometric regular-operator representation* if there exists a Dedekind complete real Banach
lattice `X : Type u` and a linear isometry `Φ : A →ₗᵢ[ℝ] RegularOperator X X` that preserves both
multiplication and binary suprema (when `A` is complete, its image is automatically norm-closed in
`RegularOperator X X`). -/
def HasIsometricRegularOperatorRepresentation (A : Type u)
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [Lattice A] : Prop :=
  ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : ConditionallyCompleteLattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X)
    (_ : HasSolidNorm X) (_ : CompleteSpace X)
    (Φ : A →ₗᵢ[ℝ] RegularOperator X X),
    (∀ a b : A, Φ (a * b) = Φ a * Φ b) ∧
    (∀ a b : A, Φ (a ⊔ b) = Φ a ⊔ Φ b)

theorem hasIsometricRegularOperatorRepresentation_def (A : Type u)
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [Lattice A] :
    HasIsometricRegularOperatorRepresentation A =
      ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
        (_ : ConditionallyCompleteLattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X)
        (_ : HasSolidNorm X) (_ : CompleteSpace X)
        (Φ : A →ₗᵢ[ℝ] RegularOperator X X),
        (∀ a b : A, Φ (a * b) = Φ a * Φ b) ∧
        (∀ a b : A, Φ (a ⊔ b) = Φ a ⊔ Φ b) := by rfl

@[simp, grind =]
theorem hasIsometricRegularOperatorRepresentation_iff (A : Type u)
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [Lattice A] :
    HasIsometricRegularOperatorRepresentation A ↔
      ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
        (_ : ConditionallyCompleteLattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X)
        (_ : HasSolidNorm X) (_ : CompleteSpace X)
        (Φ : A →ₗᵢ[ℝ] RegularOperator X X),
        (∀ a b : A, Φ (a * b) = Φ a * Φ b) ∧
        (∀ a b : A, Φ (a ⊔ b) = Φ a ⊔ Φ b) := by rfl

/-- **Wickstead's Isometric Representation Conjecture (`Type u`)** (A. W. Wickstead, *Banach
lattice algebras: sprawling, mysterious and infuriating*, Positivity 21 (2017), 787–797, Question
5.3): every real Banach lattice algebra embeds isometrically as a subalgebra and sublattice of
`RegularOperator X X` for some Dedekind complete real Banach lattice `X`. -/
def WicksteadRepresentationConjectureUniv : Prop :=
  ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    [CompleteSpace A] [IsLatticeOrderedRing A],
    HasIsometricRegularOperatorRepresentation A

theorem wicksteadRepresentationConjectureUniv_def :
    WicksteadRepresentationConjectureUniv.{u} =
      ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A]
        [SMulCommClass ℝ A A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A]
        [HasSolidNorm A] [CompleteSpace A] [IsLatticeOrderedRing A],
        HasIsometricRegularOperatorRepresentation A := by rfl

@[simp, grind =]
theorem wicksteadRepresentationConjectureUniv_iff :
    WicksteadRepresentationConjectureUniv.{u} ↔
      ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A]
        [SMulCommClass ℝ A A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A]
        [HasSolidNorm A] [CompleteSpace A] [IsLatticeOrderedRing A],
        HasIsometricRegularOperatorRepresentation A := by rfl

/-- **Wickstead's Isometric Representation Conjecture (`Type 0`)** (Wickstead, *Positivity* 21
(2017), Question 5.3). -/
def WicksteadRepresentationConjecture : Prop := WicksteadRepresentationConjectureUniv.{0}

theorem wicksteadRepresentationConjecture_def :
    WicksteadRepresentationConjecture = WicksteadRepresentationConjectureUniv.{0} := by rfl

@[simp, grind =]
theorem wicksteadRepresentationConjecture_iff :
    WicksteadRepresentationConjecture ↔ WicksteadRepresentationConjectureUniv.{0} := by rfl

end BanachLatticeAlgebra

namespace BanachLatticeAlgebra.RegularOperator

/-- For any Dedekind complete real Banach lattice `X`, the regular operator algebra
`RegularOperator X X` tautologically satisfies `HasIsometricRegularOperatorRepresentation` via the
identity isometry. -/
theorem hasIsometricRegularOperatorRepresentation (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ConditionallyCompleteLattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X] :
    BanachLatticeAlgebra.HasIsometricRegularOperatorRepresentation (RegularOperator X X) :=
  ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, LinearIsometry.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end BanachLatticeAlgebra.RegularOperator

namespace BanachLatticeAlgebra.IsAMAlgebraWithUnit

private structure BoundedRealFun (K : Type u) where
  toLp : lp (fun _ : K ↦ ℝ) ∞

section BoundedRealFunInstances
variable {K : Type u}

private noncomputable instance instNormedAddCommGroupBoundedRealFun :
    NormedAddCommGroup (BoundedRealFun K) where
  zero := ⟨0⟩
  add x y := ⟨x.toLp + y.toLp⟩
  neg x := ⟨-x.toLp⟩
  sub x y := ⟨x.toLp - y.toLp⟩
  nsmul n x := ⟨n • x.toLp⟩
  zsmul z x := ⟨z • x.toLp⟩
  add_assoc _ _ _ := congrArg BoundedRealFun.mk (add_assoc _ _ _)
  zero_add _ := congrArg BoundedRealFun.mk (zero_add _)
  add_zero _ := congrArg BoundedRealFun.mk (add_zero _)
  nsmul_zero _ := congrArg BoundedRealFun.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg BoundedRealFun.mk (succ_nsmul _ _)
  zsmul_zero' x := congrArg BoundedRealFun.mk (SubNegMonoid.zsmul_zero' x.toLp)
  zsmul_succ' n x := congrArg BoundedRealFun.mk (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := congrArg BoundedRealFun.mk (SubNegMonoid.zsmul_neg' n x.toLp)
  neg_add_cancel _ := congrArg BoundedRealFun.mk (neg_add_cancel _)
  add_comm _ _ := congrArg BoundedRealFun.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg BoundedRealFun.mk (sub_eq_add_neg _ _)
  norm x := ‖x.toLp‖
  dist x y := dist x.toLp y.toLp
  dist_self x := dist_self x.toLp
  dist_comm x y := dist_comm x.toLp y.toLp
  dist_triangle x y z := dist_triangle x.toLp y.toLp z.toLp
  dist_eq x y := by
    change dist x.toLp y.toLp = ‖-x.toLp + y.toLp‖
    rw [dist_eq_norm, show -x.toLp + y.toLp = -(x.toLp - y.toLp) by abel, norm_neg]
  eq_of_dist_eq_zero h := congrArg BoundedRealFun.mk (eq_of_dist_eq_zero h)

private noncomputable instance instNormedSpaceBoundedRealFun :
    NormedSpace ℝ (BoundedRealFun K) where
  smul c x := ⟨c • x.toLp⟩
  one_smul x := congrArg BoundedRealFun.mk (one_smul ℝ x.toLp)
  mul_smul a b x := congrArg BoundedRealFun.mk (mul_smul a b x.toLp)
  smul_zero a := congrArg BoundedRealFun.mk (smul_zero a)
  smul_add a x y := congrArg BoundedRealFun.mk (smul_add a x.toLp y.toLp)
  add_smul a b x := congrArg BoundedRealFun.mk (add_smul a b x.toLp)
  zero_smul x := congrArg BoundedRealFun.mk (zero_smul ℝ x.toLp)
  norm_smul_le c x := norm_smul_le c x.toLp

private noncomputable def boundedRealFunIso : BoundedRealFun K ≃ᵢ lp (fun _ : K ↦ ℝ) ∞ where
  toFun := BoundedRealFun.toLp
  invFun := BoundedRealFun.mk
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

private instance instCompleteSpaceBoundedRealFun : CompleteSpace (BoundedRealFun K) :=
  (boundedRealFunIso (K := K)).completeSpace

private lemma memℓp_infty_of_bound {g : K → ℝ} {C : ℝ} (hg : ∀ t : K, |g t| ≤ C) :
    Memℓp g ∞ :=
  memℓp_infty ⟨C, by rintro _ ⟨t, rfl⟩; exact (Real.norm_eq_abs (g t)).trans_le (hg t)⟩

private lemma abs_toLp_le_norm (x : BoundedRealFun K) (t : K) : |x.toLp t| ≤ ‖x‖ :=
  (Real.norm_eq_abs _).symm.trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero x.toLp t)

private instance instPartialOrderBoundedRealFun : PartialOrder (BoundedRealFun K) where
  le x y := ∀ t : K, x.toLp t ≤ y.toLp t
  le_refl x t := le_refl (x.toLp t)
  le_trans _ _ _ hxy hyz t := (hxy t).trans (hyz t)
  le_antisymm _ _ hxy hyx := congrArg BoundedRealFun.mk <| Subtype.ext <|
    funext fun t ↦ le_antisymm (hxy t) (hyx t)

private instance instLatticeBoundedRealFun : Lattice (BoundedRealFun K) where
  sup x y := ⟨⟨fun t ↦ max (x.toLp t) (y.toLp t),
    memℓp_infty_of_bound (C := max ‖x‖ ‖y‖) fun t ↦ by
      rcases le_total (x.toLp t) (y.toLp t) with h | h
      · rw [max_eq_right h]; exact (abs_toLp_le_norm y t).trans (le_max_right _ _)
      · rw [max_eq_left h]; exact (abs_toLp_le_norm x t).trans (le_max_left _ _)⟩⟩
  le_sup_left x y t := le_max_left (x.toLp t) (y.toLp t)
  le_sup_right x y t := le_max_right (x.toLp t) (y.toLp t)
  sup_le _ _ _ hxz hyz t := max_le (hxz t) (hyz t)
  inf x y := ⟨⟨fun t ↦ min (x.toLp t) (y.toLp t),
    memℓp_infty_of_bound (C := max ‖x‖ ‖y‖) fun t ↦ by
      rcases le_total (x.toLp t) (y.toLp t) with h | h
      · rw [min_eq_left h]; exact (abs_toLp_le_norm x t).trans (le_max_left _ _)
      · rw [min_eq_right h]; exact (abs_toLp_le_norm y t).trans (le_max_right _ _)⟩⟩
  inf_le_left x y t := min_le_left (x.toLp t) (y.toLp t)
  inf_le_right x y t := min_le_right (x.toLp t) (y.toLp t)
  le_inf _ _ _ hzx hzy t := le_min (hzx t) (hzy t)

private noncomputable instance instSupSetBoundedRealFun : SupSet (BoundedRealFun K) where
  sSup S := by
    classical
    exact if h : S.Nonempty ∧ BddAbove S then
      ⟨⟨fun t ↦ sSup ((fun x : BoundedRealFun K ↦ x.toLp t) '' S), by
        obtain ⟨⟨x₀, hx₀⟩, u, hu⟩ := h
        refine memℓp_infty_of_bound (C := max ‖x₀‖ ‖u‖) fun t ↦ abs_le.mpr ⟨?_, ?_⟩
        · have hb_t : BddAbove ((fun x : BoundedRealFun K ↦ x.toLp t) '' S) :=
            ⟨u.toLp t, by rintro _ ⟨x, hx, rfl⟩; exact hu hx t⟩
          have hm_t : x₀.toLp t ∈ (fun x : BoundedRealFun K ↦ x.toLp t) '' S := ⟨x₀, hx₀, rfl⟩
          calc -max ‖x₀‖ ‖u‖ ≤ -‖x₀‖ := neg_le_neg (le_max_left _ _)
            _ ≤ x₀.toLp t := neg_le_of_abs_le (abs_toLp_le_norm x₀ t)
            _ ≤ sSup ((fun x : BoundedRealFun K ↦ x.toLp t) '' S) := le_csSup hb_t hm_t
        · have hne_t : ((fun x : BoundedRealFun K ↦ x.toLp t) '' S).Nonempty :=
            ⟨x₀.toLp t, x₀, hx₀, rfl⟩
          exact (csSup_le hne_t (by rintro _ ⟨x, hx, rfl⟩; exact hu hx t)).trans
            ((le_abs_self _).trans ((abs_toLp_le_norm u t).trans (le_max_right _ _)))⟩⟩
    else 0

private noncomputable instance instInfSetBoundedRealFun : InfSet (BoundedRealFun K) where
  sInf S := by
    classical
    exact if h : S.Nonempty ∧ BddBelow S then
      ⟨⟨fun t ↦ sInf ((fun x : BoundedRealFun K ↦ x.toLp t) '' S), by
        obtain ⟨⟨x₀, hx₀⟩, l, hl⟩ := h
        refine memℓp_infty_of_bound (C := max ‖x₀‖ ‖l‖) fun t ↦ abs_le.mpr ⟨?_, ?_⟩
        · have hne_t : ((fun x : BoundedRealFun K ↦ x.toLp t) '' S).Nonempty :=
            ⟨x₀.toLp t, x₀, hx₀, rfl⟩
          calc -max ‖x₀‖ ‖l‖ ≤ -‖l‖ := neg_le_neg (le_max_right _ _)
            _ ≤ l.toLp t := neg_le_of_abs_le (abs_toLp_le_norm l t)
            _ ≤ sInf ((fun x : BoundedRealFun K ↦ x.toLp t) '' S) :=
              le_csInf hne_t (by rintro _ ⟨x, hx, rfl⟩; exact hl hx t)
        · have hb_t : BddBelow ((fun x : BoundedRealFun K ↦ x.toLp t) '' S) :=
            ⟨l.toLp t, by rintro _ ⟨x, hx, rfl⟩; exact hl hx t⟩
          have hm_t : x₀.toLp t ∈ (fun x : BoundedRealFun K ↦ x.toLp t) '' S := ⟨x₀, hx₀, rfl⟩
          exact (csInf_le hb_t hm_t).trans
            ((le_abs_self _).trans ((abs_toLp_le_norm x₀ t).trans (le_max_left _ _)))⟩⟩
    else 0

private noncomputable instance instConditionallyCompleteLatticeBoundedRealFun :
    ConditionallyCompleteLattice (BoundedRealFun K) where
  isLUB_csSup S hNe hBdd := by
    refine ⟨fun x hx t ↦ ?_, fun u hu t ↦ ?_⟩
    · dsimp only [sSup]
      split_ifs with h
      · obtain ⟨_, w, hw⟩ := h
        have hb_t : BddAbove ((fun y : BoundedRealFun K ↦ y.toLp t) '' S) :=
          ⟨w.toLp t, by rintro _ ⟨y, hy, rfl⟩; exact hw hy t⟩
        exact le_csSup hb_t ⟨x, hx, rfl⟩
      · exact absurd ⟨hNe, hBdd⟩ h
    · dsimp only [sSup]
      split_ifs with h
      · exact csSup_le (hNe.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hu hx t)
      · exact absurd ⟨hNe, hBdd⟩ h
  isGLB_csInf S hNe hBdd := by
    refine ⟨fun x hx t ↦ ?_, fun l hl t ↦ ?_⟩
    · dsimp only [sInf]
      split_ifs with h
      · obtain ⟨_, w, hw⟩ := h
        have hb_t : BddBelow ((fun y : BoundedRealFun K ↦ y.toLp t) '' S) :=
          ⟨w.toLp t, by rintro _ ⟨y, hy, rfl⟩; exact hw hy t⟩
        exact csInf_le hb_t ⟨x, hx, rfl⟩
      · exact absurd ⟨hNe, hBdd⟩ h
    · dsimp only [sInf]
      split_ifs with h
      · exact le_csInf (hNe.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hl hx t)
      · exact absurd ⟨hNe, hBdd⟩ h

private instance instIsOrderedAddMonoidBoundedRealFun : IsOrderedAddMonoid (BoundedRealFun K) where
  add_le_add_left _ _ hxy z t := add_le_add_left (hxy t) (z.toLp t)

private instance instPosSMulMonoBoundedRealFun : PosSMulMono ℝ (BoundedRealFun K) where
  smul_le_smul_of_nonneg_left _ hc _ _ hxy t := smul_le_smul_of_nonneg_left (hxy t) hc

private lemma toLp_abs (x : BoundedRealFun K) (t : K) : (|x|).toLp t = |x.toLp t| :=
  (abs_eq_max_neg (a := x.toLp t)).symm

private instance instHasSolidNormBoundedRealFun : HasSolidNorm (BoundedRealFun K) where
  solid x y hxy :=
    lp.norm_le_of_forall_le (norm_nonneg y) fun t ↦ by
      have ht : |x.toLp t| ≤ |y.toLp t| := by
        simpa only [toLp_abs] using hxy t
      exact (Real.norm_eq_abs (x.toLp t)).trans_le (ht.trans (abs_toLp_le_norm y t))

private noncomputable def mulBoundedCLM {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ℝ)) : BoundedRealFun K →L[ℝ] BoundedRealFun K :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨⟨fun t ↦ f t * x.toLp t,
        memℓp_infty_of_bound (C := ‖f‖ * ‖x‖) fun t ↦ by
          rw [abs_mul]
          exact mul_le_mul ((Real.norm_eq_abs (f t)).symm.trans_le
            (ContinuousMap.norm_coe_le_norm f t)) (abs_toLp_le_norm x t)
            (abs_nonneg _) (norm_nonneg f)⟩⟩
      map_add' := fun x y ↦ congrArg BoundedRealFun.mk <| Subtype.ext <|
        funext fun t ↦ mul_add (f t) (x.toLp t) (y.toLp t)
      map_smul' := fun c x ↦ congrArg BoundedRealFun.mk <| Subtype.ext <|
        funext fun t ↦ by change f t * (c * x.toLp t) = c * (f t * x.toLp t); ring }
    ‖f‖ fun x ↦
      lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg f) (norm_nonneg x)) fun t ↦ by
        change ‖f t * x.toLp t‖ ≤ ‖f‖ * ‖x‖
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm f t)
          ((Real.norm_eq_abs _).trans_le (abs_toLp_le_norm x t))
          (norm_nonneg _) (norm_nonneg f)

private lemma mulBoundedCLM_isRegular {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ℝ)) : (mulBoundedCLM f).IsRegular := by
  refine ⟨mulBoundedCLM f⁺, mulBoundedCLM f⁻,
    (isPositiveLinearMap_iff _).mpr fun x hx t ↦ mul_nonneg (posPart_nonneg f t) (hx t),
    (isPositiveLinearMap_iff _).mpr fun x hx t ↦ mul_nonneg (negPart_nonneg f t) (hx t), ?_⟩
  ext x : 1
  refine congrArg BoundedRealFun.mk (Subtype.ext (funext fun t ↦ ?_))
  change f t * x.toLp t = f⁺ t * x.toLp t - f⁻ t * x.toLp t
  rw [← sub_mul, ← ContinuousMap.sub_apply, posPart_sub_negPart]

private noncomputable def mulBoundedReg {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ℝ)) : RegularOperator (BoundedRealFun K) (BoundedRealFun K) :=
  ⟨mulBoundedCLM f, mulBoundedCLM_isRegular f⟩

private lemma mulBoundedReg_sup {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (f g : C(K, ℝ)) : mulBoundedReg (f ⊔ g) = mulBoundedReg f ⊔ mulBoundedReg g := by
  have hmono : Monotone (mulBoundedReg (K := K)) := fun a b hab x hx t ↦
    _root_.mul_le_mul_of_nonneg_right (hab t) (hx t)
  refine le_antisymm ?_ (sup_le (hmono le_sup_left) (hmono le_sup_right))
  intro x hx
  classical
  let x₁ : BoundedRealFun K := ⟨⟨fun s ↦ if g s ≤ f s then x.toLp s else 0,
    memℓp_infty_of_bound (C := ‖x‖) fun s ↦ by
      split_ifs
      · exact abs_toLp_le_norm x s
      · simp⟩⟩
  let x₂ : BoundedRealFun K := ⟨⟨fun s ↦ if g s ≤ f s then 0 else x.toLp s,
    memℓp_infty_of_bound (C := ‖x‖) fun s ↦ by
      split_ifs
      · simp
      · exact abs_toLp_le_norm x s⟩⟩
  have hx₁ : 0 ≤ x₁ := fun s ↦ by
    change 0 ≤ if g s ≤ f s then x.toLp s else 0; split_ifs; exacts [hx s, le_rfl]
  have hx₂ : 0 ≤ x₂ := fun s ↦ by
    change 0 ≤ if g s ≤ f s then 0 else x.toLp s; split_ifs; exacts [le_rfl, hx s]
  have hx_sum : x₁ + x₂ = x := congrArg BoundedRealFun.mk <| Subtype.ext <| funext fun s ↦ by
    change (if g s ≤ f s then x.toLp s else 0) + (if g s ≤ f s then 0 else x.toLp s) = x.toLp s
    split_ifs <;> simp
  have hsplit : mulBoundedReg (f ⊔ g) x = mulBoundedReg f x₁ + mulBoundedReg g x₂ :=
    congrArg BoundedRealFun.mk <| Subtype.ext <| funext fun s ↦ by
      change max (f s) (g s) * x.toLp s =
        f s * (if g s ≤ f s then x.toLp s else 0) + g s * (if g s ≤ f s then 0 else x.toLp s)
      split_ifs with hgf
      · rw [max_eq_left hgf, mul_zero, add_zero]
      · rw [max_eq_right (le_of_not_ge hgf), mul_zero, zero_add]
  have hle₁ : mulBoundedReg f x₁ ≤ (mulBoundedReg f ⊔ mulBoundedReg g) x₁ :=
    RegularOperator.le_iff.mp le_sup_left hx₁
  have hle₂ : mulBoundedReg g x₂ ≤ (mulBoundedReg f ⊔ mulBoundedReg g) x₂ :=
    RegularOperator.le_iff.mp le_sup_right hx₂
  rw [hsplit, ← hx_sum, map_add]
  exact add_le_add hle₁ hle₂

private lemma norm_mulBoundedReg {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ℝ)) : ‖mulBoundedReg f‖ = ‖f‖ := by
  have habs : |mulBoundedReg f| = mulBoundedReg |f| := by
    change mulBoundedReg f ⊔ -mulBoundedReg f = mulBoundedReg (f ⊔ -f)
    have hneg : -mulBoundedReg f = mulBoundedReg (-f) := by
      ext x : 1
      exact congrArg BoundedRealFun.mk (Subtype.ext (funext fun t ↦ (neg_mul (f t) _).symm))
    rw [hneg, mulBoundedReg_sup]
  rw [RegularOperator.norm_def, habs]
  change ‖mulBoundedCLM |f|‖ = ‖f‖
  have hle : ‖mulBoundedCLM |f|‖ ≤ ‖f‖ := by
    have h1 : ‖mulBoundedCLM |f|‖ ≤ ‖(|f| : C(K, ℝ))‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
    rwa [norm_abs_eq_norm] at h1
  refine le_antisymm hle ((ContinuousMap.norm_le f (norm_nonneg _)).mpr fun t ↦ ?_)
  let ones : BoundedRealFun K := ⟨⟨fun _ ↦ 1, memℓp_infty_of_bound (C := 1) fun _ ↦ by norm_num⟩⟩
  have hones : ‖ones‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun _ ↦ by
    change ‖(1 : ℝ)‖ ≤ 1; norm_num
  calc ‖f t‖ = |(|f| : C(K, ℝ)) t * 1| := by
        rw [mul_one, ContinuousMap.abs_apply, abs_abs, Real.norm_eq_abs]
    _ ≤ ‖mulBoundedCLM |f| ones‖ := abs_toLp_le_norm (mulBoundedCLM |f| ones) t
    _ ≤ ‖mulBoundedCLM |f|‖ * ‖ones‖ := (mulBoundedCLM |f|).le_opNorm ones
    _ ≤ ‖mulBoundedCLM |f|‖ := mul_le_of_le_one_right (norm_nonneg _) hones

private noncomputable def continuousMapToRegLI (K : Type u) [TopologicalSpace K]
    [CompactSpace K] :
    C(K, ℝ) →ₗᵢ[ℝ] RegularOperator (BoundedRealFun K) (BoundedRealFun K) where
  toFun := mulBoundedReg
  map_add' f g := by
    ext x : 1
    exact congrArg BoundedRealFun.mk (Subtype.ext (funext fun t ↦ add_mul (f t) (g t) (x.toLp t)))
  map_smul' c f := by
    ext x : 1
    exact congrArg BoundedRealFun.mk (Subtype.ext (funext fun t ↦ mul_assoc c (f t) (x.toLp t)))
  norm_map' := norm_mulBoundedReg

end BoundedRealFunInstances

/-- **Unital `AM`-Algebras Satisfy Wickstead's Representation Question**: every complete real
unital `AM`-algebra `A` embeds linearly, multiplicatively, lattice-homomorphically, and
isometrically into `RegularOperator X X` for a Dedekind complete real Banach lattice `X`. -/
theorem hasIsometricRegularOperatorRepresentation (A : Type u)
    [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [CompleteSpace A]
    [IsAMAlgebraWithUnit A] :
    BanachLatticeAlgebra.HasIsometricRegularOperatorRepresentation A := by
  obtain ⟨K, tK, cK, _, _, Ψ, _, hΨmul, hΨsup, _⟩ :=
    BanachLatticeAlgebra.exists_linearIsometryEquiv_continuousMap_mul (A := A)
  let Φ : A →ₗᵢ[ℝ] RegularOperator (BoundedRealFun K) (BoundedRealFun K) :=
    (continuousMapToRegLI K).comp Ψ.toLinearIsometry
  refine ⟨BoundedRealFun K, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Φ, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · change mulBoundedReg (Ψ (a * b)) = mulBoundedReg (Ψ a) * mulBoundedReg (Ψ b)
    rw [hΨmul]
    ext x : 1
    exact congrArg BoundedRealFun.mk (Subtype.ext (funext fun t ↦ mul_assoc _ _ _))
  · change mulBoundedReg (Ψ (a ⊔ b)) = mulBoundedReg (Ψ a) ⊔ mulBoundedReg (Ψ b)
    rw [hΨsup, mulBoundedReg_sup]

end BanachLatticeAlgebra.IsAMAlgebraWithUnit

namespace BanachLatticeAlgebra.BanachLatticeComplexification

/-- **Properness witness for `complexOrderIdeal 1`**: on
`A = RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)`, the complex principal-unit ideal is strictly between
`⊥` and `⊤`. -/
theorem bot_lt_and_lt_top_complexOrderIdeal_one_regularOperator :
    ⊥ < complexOrderIdeal
        (1 : BanachLatticeComplexification (RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ))) ∧
      complexOrderIdeal
        (1 : BanachLatticeComplexification (RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ))) < ⊤ := by
  obtain ⟨hpos, hreg, hnot_cent, hbot, htop⟩ :=
    CentralOperator.finTwoSwapCLM_positive_regular_not_isCentral
  refine ⟨bot_lt_iff_ne_bot.mpr fun hb ↦ hbot.ne' ?_, lt_top_iff_ne_top.mpr fun ht ↦ htop.ne ?_⟩
  · refine eq_bot_iff.mpr fun R hR ↦ ?_
    have hm : ofReal R ∈ complexOrderIdeal 1 :=
      mem_complexOrderIdeal_one_iff.mpr ⟨hR, (orderUnitSubmodule 1).zero_mem⟩
    rw [hb, Submodule.mem_bot] at hm
    exact (Submodule.mem_bot ℝ).mpr (congrArg re hm)
  · refine eq_top_iff.mpr fun R _ ↦ ?_
    have hm : ofReal R ∈ complexOrderIdeal 1 := by rw [ht]; trivial
    exact (mem_complexOrderIdeal_one_iff.mp hm).1

end BanachLatticeAlgebra.BanachLatticeComplexification

