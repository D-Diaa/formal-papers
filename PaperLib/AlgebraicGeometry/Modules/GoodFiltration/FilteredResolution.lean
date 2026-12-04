module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Graded
public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Equivalence
public import PaperLib.RingTheory.GradedResolution.GradedExtCodimension

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.DirectSum.Internal

/-!
# Strict Filtered Free Resolutions over the Weyl Algebra

Develops shifted good filtrations `shiftedFreeFiltration` on finite free `WeylAlgebra K σ`
modules, the `ℤ`-graded `MvPolynomial (σ ⊕ σ) K`-module `GradedAssocMod K σ Γ`, strict filtered
lifting, length-`2 * Fintype.card σ` strictly filtered free resolutions, and the global projective
dimension bound `2 * Fintype.card σ` over characteristic-zero fields using standard Lean axioms.

## Main definitions

* `PaperLib.WeylAlgebra.shiftedFreeFiltration`: shifted Bernstein filtration on
  `Fin r → WeylAlgebra K σ`.
* `PaperLib.WeylAlgebra.GradedAssocMod`: wrapper equipping `AssociatedGradedModule Γ` with its
  `MvPolynomial (σ ⊕ σ) K`-module structure and `ℤ`-grading `gradedAssocZPiece`.
* `PaperLib.WeylAlgebra.mapGradedAssocMod`: induced `MvPolynomial (σ ⊕ σ) K`-linear map between
  `GradedAssocMod` wrappers of filtered modules.
* `PaperLib.WeylAlgebra.gradedAssocShiftedFreeEquiv`: `MvPolynomial (σ ⊕ σ) K`-linear equivalence
  identifying `Fin r → MvPolynomial (σ ⊕ σ) K` with `GradedAssocMod` of a shifted free filtration.
* `PaperLib.WeylAlgebra.StrictBernsteinFreeResolution`: strictly filtered free resolution of length
  at most `2 * Fintype.card σ` for a Bernstein-filtered `WeylAlgebra K σ`-module.

## Main results

* `PaperLib.WeylAlgebra.isGoodModuleFiltration_shiftedFreeFiltration`: `shiftedFreeFiltration` is
  a good `bernsteinFiltration K σ`-module filtration.
* `PaperLib.WeylAlgebra.instModuleFiniteGradedAssocMod`: `GradedAssocMod K σ Γ` is finitely
  generated over `MvPolynomial (σ ⊕ σ) K` whenever `Γ` is good.
* `PaperLib.WeylAlgebra.gradedAssocShiftedFreeEquiv_mem_iff`: degree-preservation criterion for
  `gradedAssocShiftedFreeEquiv`, yielding projectivity of `GradedAssocMod` on shifted free modules.
* `PaperLib.WeylAlgebra.exists_strict_filtered_free_surjection`: strict filtered free surjection
  theorem with good kernel filtration and exact associated graded sequence.
* `PaperLib.WeylAlgebra.exists_strictBernsteinFreeResolution`: existence of a strictly filtered free
  resolution of length at most `2 * Fintype.card σ` over a characteristic-zero field.
* `PaperLib.WeylAlgebra.hasProjectiveDimensionLE_two_mul_card`: every finitely generated left
  `WeylAlgebra K σ`-module over a characteristic-zero field has projective dimension at most
  `2 * Fintype.card σ`.

## References

* M. Kashiwara, *D-Modules and Microlocal Calculus*, Translations of Mathematical Monographs 217,
  American Mathematical Society, 2003.
* J.-E. Björk, *Rings of Differential Operators*, North-Holland Mathematical Library 21,
  North-Holland, 1979, Chapter 2.
* A. Borel, P.-P. Grivel, B. Kaup, A. Haefliger, B. Malgrange, and F. Ehlers,
  *Algebraic D-Modules*, Perspectives in Mathematics 2, Academic Press, 1987.
-/

public section
open scoped DirectSum
namespace PaperLib.WeylAlgebra
open _root_.WeylAlgebra _root_.Algebra.Filtration PaperLib.MvPolynomial

/-! ### Section 1: Shifted good filtrations on finite free `WeylAlgebra` modules -/
section ShiftedFreeFiltration
variable (K σ : Type*) [CommRing K] {r : ℕ} (shift : Fin r → ℕ)

/-- Shifted Bernstein filtration on `Fin r → WeylAlgebra K σ`. -/
@[expose] noncomputable def shiftedFreeFiltration (m : ℕ) :
    Submodule K (Fin r → WeylAlgebra K σ) where
  carrier := {v | ∀ i, if shift i ≤ m then v i ∈ bernsteinFiltration K σ (m - shift i) else v i = 0}
  zero_mem' i := by split_ifs <;> simp
  add_mem' {u v} hu hv i := by
    have h₁ := hu i; have h₂ := hv i; split_ifs at h₁ h₂ ⊢
    exacts [(bernsteinFiltration K σ _).add_mem h₁ h₂, by rw [Pi.add_apply, h₁, h₂, add_zero]]
  smul_mem' c {v} hv i := by
    have h₁ := hv i; split_ifs at h₁ ⊢
    exacts [(bernsteinFiltration K σ _).smul_mem c h₁, by rw [Pi.smul_apply, h₁, smul_zero]]

variable {K σ shift}

/-- Membership characterization of `shiftedFreeFiltration K σ shift m`. -/
@[grind =] theorem mem_shiftedFreeFiltration_iff {m : ℕ} {v : Fin r → WeylAlgebra K σ} :
    v ∈ shiftedFreeFiltration K σ shift m ↔
      ∀ i, if shift i ≤ m then v i ∈ bernsteinFiltration K σ (m - shift i) else v i = 0 := Iff.rfl

private lemma pi_single_mem {i : Fin r} {d : ℕ} {a : WeylAlgebra K σ}
    (ha : a ∈ bernsteinFiltration K σ d) :
    Pi.single i a ∈ shiftedFreeFiltration K σ shift (d + shift i) := fun j ↦ by
  by_cases hji : j = i; · subst hji; simpa [Nat.add_sub_cancel] using ha
  · rw [Pi.single_eq_of_ne hji]; split_ifs <;> simp

/-- The `i`-th standard basis vector `Pi.single i 1` lies in
`shiftedFreeFiltration K σ shift (shift i)`. -/
theorem shiftedFreeFiltration_pi_single_one_mem (i : Fin r) :
    Pi.single i (1 : WeylAlgebra K σ) ∈ shiftedFreeFiltration K σ shift (shift i) := by
  simpa using pi_single_mem (shift := shift) (i := i) (SetLike.one_mem_graded _)

private lemma pi_eq_sum_ite_single {m : ℕ} {v : Fin r → WeylAlgebra K σ}
    (hv : v ∈ shiftedFreeFiltration K σ shift m) :
    v = ∑ i : Fin r, if shift i ≤ m then Pi.single i (v i) else 0 := by
  ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
  · have hvj := hv j; split_ifs with hj <;> simp_all
  · intro i _ hij; split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

variable (K σ shift)

/-- Monotonicity of `shiftedFreeFiltration K σ shift` in the filtration degree. -/
theorem monotone_shiftedFreeFiltration : Monotone (shiftedFreeFiltration K σ shift) := by
  intro m n hmn v hv i; have hvi := hv i; by_cases hm : shift i ≤ m
  · simp only [hm, ↓reduceIte] at hvi; simp only [hm.trans hmn, ↓reduceIte]
    exact bernsteinFiltration_mono (by omega) hvi
  · simp only [hm, ↓reduceIte] at hvi; split_ifs <;> simp [hvi]

/-- `SetLike.GradedSMul` instance on `shiftedFreeFiltration K σ shift`. -/
instance instGradedSMulShiftedFreeFiltration :
    SetLike.GradedSMul (bernsteinFiltration K σ) (shiftedFreeFiltration K σ shift) where
  smul_mem {p q a v} ha hv i := by
    have hvi := hv i; simp only [vadd_eq_add]; by_cases hq : shift i ≤ q
    · simp only [hq, ↓reduceIte] at hvi; simp only [hq.trans (Nat.le_add_left q p), ↓reduceIte]
      rw [Pi.smul_apply, smul_eq_mul, show p + q - shift i = p + (q - shift i) by omega]
      exact SetLike.mul_mem_graded ha hvi
    · simp only [hq, ↓reduceIte] at hvi; split_ifs <;> simp [hvi]

/-- `IsModuleFiltration` instance on `shiftedFreeFiltration K σ shift`. -/
instance instIsModuleFiltrationShiftedFreeFiltration :
    IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ))
      (shiftedFreeFiltration K σ shift) (modulePrev (shiftedFreeFiltration K σ shift)) :=
  isModuleFiltration (monotone_shiftedFreeFiltration K σ shift)

/-- Exhaustivity of `shiftedFreeFiltration K σ shift`. -/
instance isExhaustiveModule_shiftedFreeFiltration :
    IsExhaustiveModule (shiftedFreeFiltration K σ shift) := by
  refine (isExhaustiveModule_iff_forall_exists_mem
    (monotone_shiftedFreeFiltration K σ shift)).mpr fun v ↦ ?_
  choose d hd using fun i : Fin r ↦ exists_mem (bernsteinFiltration K σ) (v i)
  refine ⟨Finset.univ.sup fun i ↦ shift i + d i, fun i ↦ ?_⟩
  have hle : shift i + d i ≤ Finset.univ.sup fun j ↦ shift j + d j :=
    Finset.le_sup (f := fun j ↦ shift j + d j) (Finset.mem_univ i)
  have hi : shift i ≤ Finset.univ.sup fun j ↦ shift j + d j := (Nat.le_add_right _ _).trans hle
  simp only [hi, ↓reduceIte]
  exact bernsteinFiltration_mono (by omega) (hd i)

/-- `shiftedFreeFiltration K σ shift` is a good `bernsteinFiltration K σ`-module filtration. -/
theorem isGoodModuleFiltration_shiftedFreeFiltration :
    IsGoodModuleFiltration (bernsteinFiltration K σ) (shiftedFreeFiltration K σ shift) := by
  rw [isGoodModuleFiltration_iff_exists_generators]
  refine ⟨r, shift, fun i ↦ ⟨Pi.single i 1, shiftedFreeFiltration_pi_single_one_mem i⟩,
    fun m ↦ le_antisymm
      (fun v hv ↦ ?_) (iSup₂_le fun i hi ↦ Submodule.map_le_iff_le_comap.mpr fun a ha ↦ ?_)⟩
  · rw [pi_eq_sum_ite_single hv]; refine Submodule.sum_mem _ fun i _ ↦ ?_; split_ifs with hi
    · have hvi := hv i; simp only [hi, ↓reduceIte] at hvi
      exact Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem hi ⟨v i, hvi, by
        ext j; by_cases hji : j = i <;> simp [LinearMap.toSpanSingleton_apply, hji]⟩
    · exact zero_mem _
  · change a • Pi.single i (1 : WeylAlgebra K σ) ∈ shiftedFreeFiltration K σ shift m
    rw [show a • Pi.single i (1 : WeylAlgebra K σ) = Pi.single i a by
      ext j; by_cases hji : j = i <;> simp [hji]]
    exact (Nat.sub_add_cancel hi) ▸ pi_single_mem (shift := shift) (i := i) ha

/-- Every step `shiftedFreeFiltration K σ shift m` is finitely generated over `K`. -/
instance finite_shiftedFreeFiltration [IsDomain K] [CharZero K] [IsNoetherianRing K] [Finite σ]
    (m : ℕ) : Module.Finite K (shiftedFreeFiltration K σ shift m) := by
  let emb : shiftedFreeFiltration K σ shift m →ₗ[K] (Fin r → bernsteinFiltration K σ m) :=
    { toFun := fun v i ↦ ⟨v.1 i, by
        have hvi := v.2 i; split_ifs at hvi
        exacts [bernsteinFiltration_mono (Nat.sub_le _ _) hvi, hvi ▸ zero_mem _]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ : IsNoetherian K (Fin r → bernsteinFiltration K σ m) :=
    isNoetherian_of_isNoetherianRing_of_finite K _
  exact Module.Finite.of_injective emb fun _ _ h ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
end ShiftedFreeFiltration

/-! ### Section 2: `ℤ`-graded `MvPolynomial (σ ⊕ σ) K`-module wrapper -/

/-- Wrapper equipping `AssociatedGradedModule Γ` with its `ℤ`-graded `MvPolynomial` action. -/
@[ext] structure GradedAssocMod (K σ : Type*) [CommRing K] {N : Type*} [AddCommGroup N]
    [Module K N] (Γ : ℕ → Submodule K N) where
  /-- Underlying element of `Algebra.Filtration.AssociatedGradedModule Γ`. -/
  toAssociatedGradedModule : AssociatedGradedModule Γ

section WrapperInstances
variable {K σ N : Type*} [CommRing K] [AddCommGroup N] [Module K N] {Γ : ℕ → Submodule K N}
open GradedAssocMod (ext)

/-- Additive commutative group instance on `GradedAssocMod K σ Γ`. -/
instance instAddCommGroupGradedAssocMod : AddCommGroup (GradedAssocMod K σ Γ) :=
  { zero := ⟨0⟩, add := fun x y ↦ ⟨x.1 + y.1⟩, neg := fun x ↦ ⟨-x.1⟩, sub := fun x y ↦ ⟨x.1 - y.1⟩,
    nsmul := fun n x ↦ ⟨n • x.1⟩, zsmul := fun z x ↦ ⟨z • x.1⟩,
    add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _), zero_add := fun _ ↦ ext (zero_add _),
    add_zero := fun _ ↦ ext (add_zero _), nsmul_zero := fun _ ↦ ext (zero_nsmul _),
    nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _), zsmul_zero' := fun _ ↦ ext (zero_zsmul _),
    zsmul_succ' := fun _ x ↦ ext (SubNegMonoid.zsmul_succ' _ x.1),
    zsmul_neg' := fun _ x ↦ ext (SubNegMonoid.zsmul_neg' _ x.1),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

/-- Base `K`-module instance on `GradedAssocMod K σ Γ`. -/
instance instModuleKGradedAssocMod : Module K (GradedAssocMod K σ Γ) :=
  { smul := fun r x ↦ ⟨r • x.1⟩, one_smul := fun _ ↦ ext (one_smul _ _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun x ↦ ext (zero_smul K x.1) }

/-- Unwrapping `0` in `GradedAssocMod K σ Γ` yields `0`. -/
@[simp] theorem toAssociatedGradedModule_zero : (0 : GradedAssocMod K σ Γ).1 = 0 := rfl

/-- Unwrapping `x + y` in `GradedAssocMod K σ Γ` commutes with addition. -/
@[simp] theorem toAssociatedGradedModule_add (x y : GradedAssocMod K σ Γ) :
    (x + y).1 = x.1 + y.1 := rfl

/-- Unwrapping `-x` in `GradedAssocMod K σ Γ` commutes with negation. -/
@[simp] theorem toAssociatedGradedModule_neg (x : GradedAssocMod K σ Γ) : (-x).1 = -x.1 := rfl

/-- Unwrapping `x - y` in `GradedAssocMod K σ Γ` commutes with subtraction. -/
@[simp] theorem toAssociatedGradedModule_sub (x y : GradedAssocMod K σ Γ) :
    (x - y).1 = x.1 - y.1 := rfl

/-- Unwrapping `r • x` in `GradedAssocMod K σ Γ` commutes with `K`-scalar multiplication. -/
@[simp] theorem toAssociatedGradedModule_smul (r : K) (x : GradedAssocMod K σ Γ) :
    (r • x).1 = r • x.1 := rfl

variable (K σ Γ) in
/-- Canonical `K`-linear equivalence `GradedAssocMod K σ Γ ≃ₗ[K] AssociatedGradedModule Γ`. -/
@[expose] def GradedAssocMod.valEquiv : GradedAssocMod K σ Γ ≃ₗ[K] AssociatedGradedModule Γ :=
  { toFun := (·.1), invFun := (⟨·⟩), left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Applying `GradedAssocMod.valEquiv` returns the underlying graded module element. -/
@[simp] theorem GradedAssocMod.valEquiv_apply (x : GradedAssocMod K σ Γ) :
    GradedAssocMod.valEquiv K σ Γ x = x.1 := rfl

/-- Applying `(GradedAssocMod.valEquiv K σ Γ).symm` wraps an element of
`AssociatedGradedModule Γ`. -/
@[simp] theorem GradedAssocMod.valEquiv_symm_apply (x : AssociatedGradedModule Γ) :
    (GradedAssocMod.valEquiv K σ Γ).symm x = ⟨x⟩ := rfl

section PolyAction
variable [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N]
  [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]

/-- Scalar action of `MvPolynomial (σ ⊕ σ) K` on `GradedAssocMod K σ Γ`. -/
noncomputable instance instModuleMvPolynomialGradedAssocMod :
    Module (MvPolynomial (σ ⊕ σ) K) (GradedAssocMod K σ Γ) where
  smul p x := ⟨associatedGradedBernsteinAlgHom K σ p • x.1⟩
  one_smul x := ext (by change _ • x.1 = x.1; rw [map_one, one_smul])
  mul_smul p q x := ext (by change _ • x.1 = _; rw [map_mul, mul_smul]; rfl)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul p q x := ext (by change _ • x.1 = _; rw [map_add, add_smul]; rfl)
  zero_smul x := ext (by change _ • x.1 = 0; rw [map_zero, zero_smul])

/-- Unwrapping `p • x` expresses the `MvPolynomial` action via
`associatedGradedBernsteinAlgHom`. -/
@[simp] theorem toAssociatedGradedModule_smul_poly (p : MvPolynomial (σ ⊕ σ) K)
    (x : GradedAssocMod K σ Γ) :
    (p • x).1 = associatedGradedBernsteinAlgHom K σ p • x.1 := rfl

/-- Scalar tower instance for `K`, `MvPolynomial (σ ⊕ σ) K`, and `GradedAssocMod K σ Γ`. -/
instance instIsScalarTowerGradedAssocMod :
    IsScalarTower K (MvPolynomial (σ ⊕ σ) K) (GradedAssocMod K σ Γ) where
  smul_assoc r p x := ext (by
    change associatedGradedBernsteinAlgHom K σ (r • p) • x.1 = _
    rw [AlgHom.map_smul_of_tower, smul_assoc]; rfl)
end PolyAction
end WrapperInstances

section ZGradingAssocMod
variable (K σ : Type*) [CommRing K] {N : Type*} [AddCommGroup N] [Module K N]
  (Γ : ℕ → Submodule K N)

/-- `ℤ`-grading on `GradedAssocMod K σ Γ`. -/
@[expose] noncomputable def gradedAssocZPiece : ℤ → Submodule K (GradedAssocMod K σ Γ)
  | Int.ofNat n => (DirectSum.summand K (GradedModulePiece Γ) n).map
      (GradedAssocMod.valEquiv K σ Γ).symm.toLinearMap
  | Int.negSucc _ => ⊥

/-- In nonnegative integer degrees, `gradedAssocZPiece` is the embedded degree-`n` summand. -/
@[simp] theorem gradedAssocZPiece_natCast (n : ℕ) :
    gradedAssocZPiece K σ Γ (n : ℤ) = (DirectSum.summand K (GradedModulePiece Γ) n).map
      (GradedAssocMod.valEquiv K σ Γ).symm.toLinearMap := rfl

/-- In negative degrees, `gradedAssocZPiece` vanishes. -/
@[simp] theorem gradedAssocZPiece_of_neg {d : ℤ} (hd : d < 0) : gradedAssocZPiece K σ Γ d = ⊥ := by
  cases d with | ofNat n => exact absurd hd (not_lt.mpr (Int.natCast_nonneg n)) | negSucc _ => rfl

private lemma mem_zpiece_nat_iff {n : ℕ} {x : GradedAssocMod K σ Γ} :
    x ∈ gradedAssocZPiece K σ Γ (n : ℤ) ↔
      ∃ u : GradedModulePiece Γ n, x = ⟨DirectSum.lof K ℕ (GradedModulePiece Γ) n u⟩ := by
  rw [gradedAssocZPiece_natCast, Submodule.mem_map]; constructor
  · rintro ⟨z, hz, rfl⟩; obtain ⟨u, hu⟩ := (DirectSum.mem_summand).mp hz
    exact ⟨u, GradedAssocMod.ext (by simpa [DirectSum.lof_eq_of] using hu.symm)⟩
  · rintro ⟨u, rfl⟩; exact ⟨DirectSum.lof K ℕ _ n u, DirectSum.lof_mem_summand n u, rfl⟩

/-- `gradedAssocZPiece K σ Γ` defines an internal `ℤ`-graded decomposition. -/
noncomputable instance instDecompositionGradedAssocZPiece :
    DirectSum.Decomposition (gradedAssocZPiece K σ Γ) := by
  have hS := (DirectSum.isInternal_summand (R := K) (M := GradedModulePiece Γ)).map_linearEquiv
    (GradedAssocMod.valEquiv K σ Γ).symm
  have hZ : gradedAssocZPiece K σ Γ = TauCeti.Graded.extendByZero (fun n ↦
      (DirectSum.summand K (GradedModulePiece Γ) n).map
        (GradedAssocMod.valEquiv K σ Γ).symm.toLinearMap) := by
    ext d x; rcases lt_or_ge d 0 with hd | hd
    · rw [gradedAssocZPiece_of_neg K σ Γ hd, TauCeti.Graded.extendByZero_of_neg _ hd]
    · lift d to ℕ using hd; rw [gradedAssocZPiece_natCast, TauCeti.Graded.extendByZero_natCast]
  exact (hZ ▸ (TauCeti.Graded.isInternal_extendByZero_iff).2 hS).chooseDecomposition

private lemma algHom_mem_summand (m : ℕ) {p : MvPolynomial (σ ⊕ σ) K}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K m) :
    associatedGradedBernsteinAlgHom K σ p ∈
      DirectSum.summand K (GradedPiece (bernsteinFiltration K σ)) m := by
  classical
  let B := bernsteinFiltration K σ; let φ := associatedGradedBernsteinAlgHom K σ
  have hmul {a b x y} (hx : x ∈ DirectSum.summand K (GradedPiece B) a)
      (hy : y ∈ DirectSum.summand K (GradedPiece B) b) :
      x * y ∈ DirectSum.summand K (GradedPiece B) (a + b) := by
    obtain ⟨u, rfl⟩ := (DirectSum.mem_summand).1 hx; obtain ⟨v, rfl⟩ := (DirectSum.mem_summand).1 hy
    obtain ⟨_, rfl⟩ := principalSymbol_surjective _ _ u; obtain ⟨_, rfl⟩ :=
      principalSymbol_surjective _ _ v
    rw [← DirectSum.lof_eq_of K, ← DirectSum.lof_eq_of K, lof_principalSymbol, lof_principalSymbol,
      symbol_mul_symbol]; exact DirectSum.mem_summand.2 ⟨_, rfl⟩
  have hpow (u) (k : ℕ) : (φ (MvPolynomial.X u)) ^ k ∈ DirectSum.summand K (GradedPiece B) k := by
    induction k with
    | zero => rw [pow_zero, ← symbol_one B]; exact DirectSum.mem_summand.2 ⟨_, rfl⟩
    | succ k ih =>
      rw [pow_succ]; refine hmul ih ?_; rcases u with i | i
      · rw [show φ (MvPolynomial.X (.inl i)) = _ from associatedGradedBernsteinAlgHom_X_inl K σ i]
        exact DirectSum.mem_summand.2 ⟨_, rfl⟩
      · rw [show φ (MvPolynomial.X (.inr i)) = _ from associatedGradedBernsteinAlgHom_X_inr K σ i]
        exact DirectSum.mem_summand.2 ⟨_, rfl⟩
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  rw [← p.support_sum_monomial_coeff, map_sum]; refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hdeg : (s.sum fun _ d ↦ d) = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hs)
  rw [show MvPolynomial.monomial s (p.coeff s) = p.coeff s • MvPolynomial.monomial s 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], AlgHom.map_smul_of_tower]
  refine Submodule.smul_mem _ _ ?_; rw [← hdeg]; clear hs hdeg hp m p
  induction s using Finsupp.induction with
  | zero => rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, map_one, Finsupp.sum_zero_index,
      ← symbol_one B]; exact DirectSum.mem_summand.2 ⟨_, rfl⟩
  | single_add i d s' _ _ ih =>
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      show MvPolynomial.monomial (Finsupp.single i d + s') (1 : K) = MvPolynomial.X i ^ d *
        MvPolynomial.monomial s' 1 by rw [MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul], map_mul, map_pow]
    exact hmul (hpow i d) ih

/-- `gradedAssocZPiece K σ Γ` forms a `ℤ`-graded `MvPolynomial (σ ⊕ σ) K`-module. -/
noncomputable instance instGradedSMulGradedAssocZPiece [Module (WeylAlgebra K σ) N]
    [IsScalarTower K (WeylAlgebra K σ) N] [IsModuleFiltration (bernsteinFiltration K σ)
      (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)] :
    SetLike.GradedSMul (gradedZPiece K (σ ⊕ σ)) (gradedAssocZPiece K σ Γ) where
  smul_mem {i j p x} hp hx := by
    rw [vadd_eq_add]; rcases lt_or_ge i 0 with hi | hi
    · rw [gradedZPiece_of_neg K (σ ⊕ σ) hi, Submodule.mem_bot] at hp; simp [hp]
    rcases lt_or_ge j 0 with hj | hj
    · rw [gradedAssocZPiece_of_neg K σ Γ hj, Submodule.mem_bot] at hx; simp [hx]
    lift i to ℕ using hi; lift j to ℕ using hj; rw [gradedZPiece_natCast] at hp
    obtain ⟨u, hu⟩ := (DirectSum.mem_summand).mp (algHom_mem_summand K σ i hp)
    obtain ⟨v, rfl⟩ := (mem_zpiece_nat_iff K σ Γ).mp hx
    rw [← Int.natCast_add, mem_zpiece_nat_iff]
    refine ⟨gradedModuleSMul (bernsteinFiltration K σ) Γ i j u v, GradedAssocMod.ext ?_⟩
    rw [toAssociatedGradedModule_smul_poly, ← hu, ← DirectSum.lof_eq_of K]
    exact gradedModuleAction_def (bernsteinFiltration K σ) Γ i j u v

/-- If `Γ` is a good Bernstein filtration, `GradedAssocMod K σ Γ` is finitely generated over
`MvPolynomial (σ ⊕ σ) K`. -/
theorem instModuleFiniteGradedAssocMod [IsDomain K] [CharZero K] [Module (WeylAlgebra K σ) N]
    [IsScalarTower K (WeylAlgebra K σ) N] [IsModuleFiltration (bernsteinFiltration K σ)
      (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]
    (hgood : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) :
    Module.Finite (MvPolynomial (σ ⊕ σ) K) (GradedAssocMod K σ Γ) := by
  classical
  obtain ⟨S, hS⟩ := ((isGoodModuleFiltration_iff _ _).mp hgood).2.fg_top
  refine ⟨⟨S.image (GradedAssocMod.valEquiv K σ Γ).symm, top_unique fun x _ ↦ ?_⟩⟩
  refine Submodule.span_induction (p := fun y _ ↦ (⟨y⟩ : GradedAssocMod K σ Γ) ∈ Submodule.span
      (MvPolynomial (σ ⊕ σ) K) ((S.image (GradedAssocMod.valEquiv K σ Γ).symm : Finset _) : Set _))
    (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
    (zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ by
      change (⟨_⟩ + ⟨_⟩ : GradedAssocMod K σ Γ) ∈ _; exact add_mem h₁ h₂)
    (fun s y _ hy ↦ by
      obtain ⟨p, hp⟩ := (associatedGradedBernsteinAlgHom_bijective K σ).2 s
      rw [show (⟨s • y⟩ : GradedAssocMod K σ Γ) = p • ⟨y⟩ from GradedAssocMod.ext (by simp [hp])]
      exact Submodule.smul_mem _ p hy) (hS ▸ Submodule.mem_top : x.1 ∈ _)
end ZGradingAssocMod

/-- Over a field `K`, cumulative `K`-dimension of `gradedAssocZPiece` equals `finrank K (Γ k)`. -/
theorem finrank_gradedAssocZPiece_sum_eq {K σ N : Type*} [Field K] [AddCommGroup N] [Module K N]
    (Γ : ℕ → Submodule K N) (hmono : Monotone Γ) (_ : ∀ m : ℕ, Module.Finite K (Γ m)) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), Module.finrank K (gradedAssocZPiece K σ Γ m) =
      Module.finrank K (Γ k) := by
  have hpiece (m : ℕ) : Module.finrank K (gradedAssocZPiece K σ Γ (m : ℤ)) =
      Module.finrank K (GradedModulePiece Γ m) :=
    (((LinearEquiv.ofInjective (DirectSum.lof K ℕ (GradedModulePiece Γ) m)
      (DirectSum.of_injective m)).trans (LinearEquiv.ofEq _ _
        (DirectSum.summand_def K _ m).symm)).trans
        ((GradedAssocMod.valEquiv K σ Γ).symm.submoduleMap _)).finrank_eq.symm
  induction k with
  | zero => rw [Finset.sum_range_one, hpiece 0]
            exact (Submodule.quotEquivOfEqBot _ (by simp [modulePrev_zero])).finrank_eq
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, hpiece (k + 1)]
    have hadd := Submodule.finrank_quotient_add_finrank
      ((modulePrev Γ (k + 1)).comap (Γ (k + 1)).subtype)
    have heq : Module.finrank K ((modulePrev Γ (k + 1)).comap (Γ (k + 1)).subtype) =
        Module.finrank K (Γ k) :=
      ((LinearEquiv.ofEq _ ((Γ k).comap (Γ (k + 1)).subtype) (by rw [modulePrev_succ])).trans
        (Submodule.comapSubtypeEquivOfLe (hmono (Nat.le_succ k)))).finrank_eq
    rw [heq, add_comm] at hadd; exact hadd

section MapGradedAssocMod
variable (K σ : Type*) [CommRing K] {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module K N₁]
  [Module (WeylAlgebra K σ) N₁] [IsScalarTower K (WeylAlgebra K σ) N₁] [AddCommGroup N₂]
  [Module K N₂] [Module (WeylAlgebra K σ) N₂] [IsScalarTower K (WeylAlgebra K σ) N₂]
  [AddCommGroup N₃] [Module K N₃] [Module (WeylAlgebra K σ) N₃]
  [IsScalarTower K (WeylAlgebra K σ) N₃] {Γ₁ : ℕ → Submodule K N₁} {Γ₂ : ℕ → Submodule K N₂}
  {Γ₃ : ℕ → Submodule K N₃}
  [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ₁ (modulePrev Γ₁)]
  [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ₂ (modulePrev Γ₂)]
  [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ₃ (modulePrev Γ₃)]

/-- Induced `MvPolynomial (σ ⊕ σ) K`-linear map on `GradedAssocMod` of a filtered map. -/
@[expose] noncomputable def mapGradedAssocMod {f : N₁ →ₗ[WeylAlgebra K σ] N₂}
    (hf : IsFilteredLinearMap Γ₁ Γ₂ f) :
    GradedAssocMod K σ Γ₁ →ₗ[MvPolynomial (σ ⊕ σ) K] GradedAssocMod K σ Γ₂ where
  toFun x := ⟨mapAssociatedGradedModule (bernsteinFiltration K σ) hf x.1⟩
  map_add' x y := GradedAssocMod.ext (map_add _ x.1 y.1)
  map_smul' p x := GradedAssocMod.ext ((mapAssociatedGradedModule (bernsteinFiltration K σ)
    hf).map_smul (associatedGradedBernsteinAlgHom K σ p) x.1)

/-- Unwrapping `mapGradedAssocMod K σ hf x` recovers `mapAssociatedGradedModule`. -/
@[simp] theorem mapGradedAssocMod_apply {f : N₁ →ₗ[WeylAlgebra K σ] N₂}
    (hf : IsFilteredLinearMap Γ₁ Γ₂ f) (x : GradedAssocMod K σ Γ₁) :
    (mapGradedAssocMod K σ hf x).1 = mapAssociatedGradedModule (bernsteinFiltration K σ) hf x.1 :=
      rfl

/-- `mapGradedAssocMod` maps a module symbol to the module symbol of the image. -/
@[simp] theorem mapGradedAssocMod_moduleSymbol {f : N₁ →ₗ[WeylAlgebra K σ] N₂}
    (hf : IsFilteredLinearMap Γ₁ Γ₂ f) {n : ℕ} (x : Γ₁ n) :
    mapGradedAssocMod K σ hf ⟨moduleSymbol Γ₁ n x⟩ =
      ⟨moduleSymbol Γ₂ n ⟨f x.1, (isFilteredLinearMap_iff Γ₁ Γ₂ f).mp hf n x.2⟩⟩ :=
  GradedAssocMod.ext (mapAssociatedGradedModule_moduleSymbol (bernsteinFiltration K σ) hf x)

/-- `mapGradedAssocMod` sends the identity filtered map to the identity linear map. -/
@[simp] theorem mapGradedAssocMod_id :
    mapGradedAssocMod K σ (isFilteredLinearMap_id (A := WeylAlgebra K σ) Γ₁) = LinearMap.id :=
  LinearMap.ext fun _ ↦ GradedAssocMod.ext
    (by rw [mapGradedAssocMod_apply, mapAssociatedGradedModule_id]; rfl)

/-- `mapGradedAssocMod` preserves composition of filtered linear maps. -/
theorem mapGradedAssocMod_comp {g : N₂ →ₗ[WeylAlgebra K σ] N₃} {f : N₁ →ₗ[WeylAlgebra K σ] N₂}
    (hg : IsFilteredLinearMap Γ₂ Γ₃ g) (hf : IsFilteredLinearMap Γ₁ Γ₂ f) :
    mapGradedAssocMod K σ (hg.comp hf) =
      (mapGradedAssocMod K σ hg).comp (mapGradedAssocMod K σ hf) :=
  LinearMap.ext fun _ ↦ GradedAssocMod.ext (by
    simp only [mapGradedAssocMod_apply, LinearMap.comp_apply]
    rw [mapAssociatedGradedModule_comp (bernsteinFiltration K σ) hg hf]; rfl)

/-- `mapGradedAssocMod` preserves every `ℤ`-graded piece `gradedAssocZPiece`. -/
theorem mapGradedAssocMod_mem_gradedAssocZPiece {f : N₁ →ₗ[WeylAlgebra K σ] N₂}
    (hf : IsFilteredLinearMap Γ₁ Γ₂ f) {d : ℤ} {x : GradedAssocMod K σ Γ₁}
    (hx : x ∈ gradedAssocZPiece K σ Γ₁ d) :
    mapGradedAssocMod K σ hf x ∈ gradedAssocZPiece K σ Γ₂ d := by
  rcases lt_or_ge d 0 with hd | hd
  · rw [gradedAssocZPiece_of_neg K σ Γ₁ hd, Submodule.mem_bot] at hx; subst hx; simp
  · lift d to ℕ using hd; obtain ⟨u, rfl⟩ := (mem_zpiece_nat_iff K σ Γ₁).mp hx
    obtain ⟨_, rfl⟩ := modulePrincipalSymbol_surjective Γ₁ d u
    rw [lof_modulePrincipalSymbol, mapGradedAssocMod_moduleSymbol]
    exact (mem_zpiece_nat_iff K σ Γ₂).mpr ⟨modulePrincipalSymbol Γ₂ d _, rfl⟩

/-- `mapGradedAssocMod K σ hf` is surjective iff `mapAssociatedGradedModule` is surjective. -/
theorem surjective_mapGradedAssocMod_iff {f : N₁ →ₗ[WeylAlgebra K σ] N₂}
    (hf : IsFilteredLinearMap Γ₁ Γ₂ f) : Function.Surjective (mapGradedAssocMod K σ hf) ↔
      Function.Surjective (mapAssociatedGradedModule (bernsteinFiltration K σ) hf) :=
  ⟨fun h y ↦ let ⟨x, hx⟩ := h ⟨y⟩; ⟨x.1, congrArg (·.1) hx⟩,
   fun h y ↦ let ⟨x, hx⟩ := h y.1; ⟨⟨x⟩, GradedAssocMod.ext hx⟩⟩

/-- `mapGradedAssocMod K σ hf` is injective iff `mapAssociatedGradedModule` is injective. -/
theorem injective_mapGradedAssocMod_iff {f : N₁ →ₗ[WeylAlgebra K σ] N₂}
    (hf : IsFilteredLinearMap Γ₁ Γ₂ f) : Function.Injective (mapGradedAssocMod K σ hf) ↔
      Function.Injective (mapAssociatedGradedModule (bernsteinFiltration K σ) hf) :=
  ⟨fun h _ _ hx ↦ congrArg (·.1) (h (GradedAssocMod.ext hx)),
   fun h _ _ hx ↦ GradedAssocMod.ext (h (congrArg (·.1) hx))⟩

/-- Exactness of `(mapGradedAssocMod K σ hf, mapGradedAssocMod K σ hg)`. -/
theorem exact_mapGradedAssocMod_iff {f : N₁ →ₗ[WeylAlgebra K σ] N₂}
    {g : N₂ →ₗ[WeylAlgebra K σ] N₃} (hf : IsFilteredLinearMap Γ₁ Γ₂ f)
    (hg : IsFilteredLinearMap Γ₂ Γ₃ g) :
    Function.Exact (mapGradedAssocMod K σ hf) (mapGradedAssocMod K σ hg) ↔ Function.Exact
      (mapAssociatedGradedModule (bernsteinFiltration K σ) hf)
      (mapAssociatedGradedModule (bernsteinFiltration K σ) hg) :=
  ⟨fun h y ↦ ⟨fun hy ↦ let ⟨x, hx⟩ := (h ⟨y⟩).1 (GradedAssocMod.ext hy); ⟨x.1, congrArg (·.1) hx⟩,
    fun ⟨x, hx⟩ ↦ congrArg (·.1) ((h ⟨y⟩).2 ⟨⟨x⟩, GradedAssocMod.ext hx⟩)⟩,
   fun h y ↦ ⟨fun hy ↦ let ⟨x, hx⟩ := (h y.1).1 (congrArg (·.1) hy); ⟨⟨x⟩, GradedAssocMod.ext hx⟩,
    fun ⟨x, hx⟩ ↦ GradedAssocMod.ext ((h y.1).2 ⟨x.1, congrArg (·.1) hx⟩)⟩⟩

private lemma mapGradedAssocMod_zero
    (h0 : IsFilteredLinearMap Γ₁ Γ₂ (0 : N₁ →ₗ[WeylAlgebra K σ] N₂))
    (x : GradedAssocMod K σ Γ₁) : mapGradedAssocMod K σ h0 x = 0 := by
  obtain ⟨y⟩ := x; refine GradedAssocMod.ext <| DirectSum.ext fun n ↦ ?_
  obtain ⟨w, hw⟩ := modulePrincipalSymbol_surjective Γ₁ n (y n)
  rw [mapGradedAssocMod_apply, mapAssociatedGradedModule_apply_deg, ← hw,
    mapGradedModulePiece_principalSymbol, toAssociatedGradedModule_zero, DirectSum.zero_apply,
    modulePrincipalSymbol_eq_zero_iff]; simp
end MapGradedAssocMod

section ShiftedFreeEquiv
variable (K σ : Type*) [CommRing K] {r : ℕ} (shift : Fin r → ℕ)

private noncomputable def coordProj {i : Fin r} {n : ℕ} (hi : shift i ≤ n) :
    GradedModulePiece (shiftedFreeFiltration K σ shift) n →ₗ[K]
      GradedPiece (bernsteinFiltration K σ) (n - shift i) :=
  Submodule.mapQ ((modulePrev (shiftedFreeFiltration K σ shift) n).comap
      (shiftedFreeFiltration K σ shift n).subtype)
    ((prev (bernsteinFiltration K σ) (n - shift i)).comap (bernsteinFiltration K σ _).subtype)
    { toFun := fun w ↦ ⟨w.1 i, by simpa [hi] using w.2 i⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl }
    (fun w hw ↦ by cases n with
      | zero =>
        change w.1 ∈ modulePrev _ 0 at hw; rw [modulePrev_zero, Submodule.mem_bot] at hw; simp [hw]
      | succ n =>
        change w.1 ∈ modulePrev _ (n + 1) at hw
        rw [modulePrev_succ, mem_shiftedFreeFiltration_iff] at hw; have hwi := hw i
        change w.1 i ∈ prev (bernsteinFiltration K σ) _; split_ifs at hwi with hsi
        · rw [show n + 1 - shift i = (n - shift i) + 1 by omega, prev_succ]; exact hwi
        · rw [hwi]; exact zero_mem _)

private lemma coordProj_sym {i : Fin r} {n : ℕ} (hi : shift i ≤ n)
    (w : shiftedFreeFiltration K σ shift n) :
    coordProj K σ shift hi (modulePrincipalSymbol (shiftedFreeFiltration K σ shift) n w) =
      principalSymbol (bernsteinFiltration K σ) (n - shift i)
        ⟨w.1 i, by simpa [hi] using w.2 i⟩ := rfl

private noncomputable def shiftedFreeBasisVec (i : Fin r) :
    GradedAssocMod K σ (shiftedFreeFiltration K σ shift) :=
  ⟨moduleSymbol (shiftedFreeFiltration K σ shift) (shift i)
    ⟨Pi.single i 1, shiftedFreeFiltration_pi_single_one_mem i⟩⟩

private noncomputable def shiftedFreeHom :
    (Fin r → MvPolynomial (σ ⊕ σ) K) →ₗ[MvPolynomial (σ ⊕ σ) K]
      GradedAssocMod K σ (shiftedFreeFiltration K σ shift) where
  toFun v := ∑ i : Fin r, v i • shiftedFreeBasisVec K σ shift i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

private lemma shiftedFreeHom_pi_single (i : Fin r) (p : MvPolynomial (σ ⊕ σ) K) :
    shiftedFreeHom K σ shift (Pi.single i p) = p • shiftedFreeBasisVec K σ shift i := by
  change ∑ j : Fin r, (Pi.single i p : Fin r → _) j • shiftedFreeBasisVec K σ shift j = _
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]

private lemma coordProj_smul_basisVec {i j : Fin r} {n : ℕ} (hi : shift i ≤ n)
    (s : AssociatedGraded (bernsteinFiltration K σ)) :
    coordProj K σ shift hi ((s • (shiftedFreeBasisVec K σ shift j).1) n) =
      if j = i then s (n - shift i) else 0 := by
  let B := bernsteinFiltration K σ
  induction s using DirectSum.induction_on with
  | zero => simp
  | add u v ih₁ ih₂ =>
    rw [add_smul, DirectSum.add_apply, map_add, ih₁, ih₂, DirectSum.add_apply]; split_ifs <;> simp
  | of d u =>
    obtain ⟨a, rfl⟩ := principalSymbol_surjective B d u
    conv_lhs =>
      rw [← DirectSum.lof_eq_of K, lof_principalSymbol, shiftedFreeBasisVec,
        symbol_smul_moduleSymbol, moduleSymbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of]
    by_cases hdn : d + shift j = n
    · subst hdn; rw [DirectSum.of_eq_same, coordProj_sym]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]
        suffices ∀ k (hk : d = k) (w : B k), (w : WeylAlgebra K σ) = a.1 →
            principalSymbol B k w = (DirectSum.of (GradedPiece B) d (principalSymbol B d a)) k from
          this _ (Nat.add_sub_cancel d _).symm _ (by simp)
        rintro k rfl w hw'; rw [DirectSum.of_eq_same]
        exact congrArg (principalSymbol B d) (Subtype.ext hw')
      · simp only [hji, ↓reduceIte]; rw [principalSymbol_eq_zero_iff]
        simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · rw [DirectSum.of_eq_of_ne (d + shift j) n _ (Ne.symm hdn), map_zero]
      split_ifs with hji
      · subst hji; rw [DirectSum.of_eq_of_ne d (n - shift j) _ (by omega)]
      · rfl

variable [IsDomain K] [CharZero K]

private lemma coordProj_shiftedFreeHom {i : Fin r} {n : ℕ} (hi : shift i ≤ n)
    (v : Fin r → MvPolynomial (σ ⊕ σ) K) :
    coordProj K σ shift hi ((shiftedFreeHom K σ shift v).1 n) =
      (associatedGradedBernsteinEquiv K σ (v i)) (n - shift i) := by
  change coordProj K σ shift hi
    ((GradedAssocMod.valEquiv K σ _ (∑ j : Fin r, v j • shiftedFreeBasisVec K σ shift j)) n) = _
  rw [map_sum, DirectSum.sum_apply, map_sum, Finset.sum_eq_single i]
  · simp only [GradedAssocMod.valEquiv_apply, toAssociatedGradedModule_smul_poly,
      coordProj_smul_basisVec, ↓reduceIte]; rw [associatedGradedBernsteinEquiv_def]; rfl
  · intro j _ hji; rw [GradedAssocMod.valEquiv_apply, toAssociatedGradedModule_smul_poly,
      coordProj_smul_basisVec, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private noncomputable def shiftedFreeInvVec {p : ℕ}
    (w : shiftedFreeFiltration K σ shift p) : Fin r → MvPolynomial (σ ⊕ σ) K :=
  fun i ↦ if hi : shift i ≤ p then
    (associatedGradedBernsteinEquiv K σ).symm
      (symbol (bernsteinFiltration K σ) (p - shift i) ⟨w.1 i, by simpa [hi] using w.2 i⟩)
  else 0

private lemma shiftedFreeHom_shiftedFreeInvVec {p : ℕ}
    (w : shiftedFreeFiltration K σ shift p) :
    shiftedFreeHom K σ shift (shiftedFreeInvVec K σ shift w) =
      ⟨moduleSymbol (shiftedFreeFiltration K σ shift) p w⟩ := by
  let F := shiftedFreeFiltration K σ shift
  refine GradedAssocMod.ext ?_
  have hsum_w : w = ∑ i : Fin r, if hi : shift i ≤ p then
      ⟨Pi.single i (w.1 i), fun j ↦ by
        by_cases hji : j = i; · subst hji; simpa [hi] using w.2 j
        · rw [Pi.single_eq_of_ne hji]; split_ifs <;> simp⟩ else 0 := Subtype.ext <| by
    change w.1 = (F p).subtype (∑ i : Fin r, _); rw [map_sum]
    convert pi_eq_sum_ite_single w.2; ext i; split_ifs <;> rfl
  rw [show (shiftedFreeHom K σ shift (shiftedFreeInvVec K σ shift w)).1 =
      ∑ i : Fin r, (shiftedFreeInvVec K σ shift w i • shiftedFreeBasisVec K σ shift i).1 from
      map_sum (GradedAssocMod.valEquiv K σ F) _ Finset.univ]
  conv_rhs => rw [hsum_w, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : shift i ≤ p
  · simp only [shiftedFreeInvVec, hi, ↓reduceDIte, toAssociatedGradedModule_smul_poly]
    have hsym : ∀ z, associatedGradedBernsteinAlgHom K σ
        ((associatedGradedBernsteinEquiv K σ).symm z) = z := fun z ↦ by
      rw [show associatedGradedBernsteinAlgHom K σ =
        (associatedGradedBernsteinEquiv K σ).toAlgHom
        from by rw [associatedGradedBernsteinEquiv_def]; rfl]
      exact (associatedGradedBernsteinEquiv K σ).apply_symm_apply z
    rw [hsym, shiftedFreeBasisVec, symbol_smul_moduleSymbol]
    exact moduleSymbol_congr_deg (Nat.sub_add_cancel hi) _ _
      (by ext j; by_cases hji : j = i <;> simp [hji])
  · simp [shiftedFreeInvVec, hi]

private lemma shiftedFreeHom_bijective : Function.Bijective (shiftedFreeHom K σ shift) := by
  let F := shiftedFreeFiltration K σ shift; constructor
  · intro v₁ v₂ hv; rw [← sub_eq_zero, ← map_sub] at hv; rw [← sub_eq_zero]; funext i
    apply (associatedGradedBernsteinEquiv K σ).injective; rw [Pi.zero_apply, map_zero]; ext d
    rw [DirectSum.zero_apply, ← Nat.add_sub_cancel d (shift i),
      ← coordProj_shiftedFreeHom K σ shift (Nat.le_add_left (shift i) d), hv]; simp
  · intro ⟨y⟩; induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨v₁, hv₁⟩ := ih₁; obtain ⟨v₂, hv₂⟩ := ih₂
      exact ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂]; rfl⟩
    | of n u =>
      obtain ⟨w, rfl⟩ := modulePrincipalSymbol_surjective F n u
      refine ⟨shiftedFreeInvVec K σ shift w, ?_⟩
      rw [← DirectSum.lof_eq_of K, lof_modulePrincipalSymbol]
      exact shiftedFreeHom_shiftedFreeInvVec K σ shift w

/-- Explicit `MvPolynomial (σ ⊕ σ) K`-linear equivalence for `shiftedFreeFiltration`. -/
noncomputable def gradedAssocShiftedFreeEquiv :
    (Fin r → MvPolynomial (σ ⊕ σ) K) ≃ₗ[MvPolynomial (σ ⊕ σ) K]
      GradedAssocMod K σ (shiftedFreeFiltration K σ shift) :=
  LinearEquiv.ofBijective (shiftedFreeHom K σ shift) (shiftedFreeHom_bijective K σ shift)

/-- `gradedAssocShiftedFreeEquiv` sends the `i`-th standard basis vector `Pi.single i 1` to the
degree-`shift i` module symbol of `Pi.single i 1`. -/
theorem gradedAssocShiftedFreeEquiv_pi_single (i : Fin r) :
    gradedAssocShiftedFreeEquiv K σ shift (Pi.single i 1) =
      ⟨moduleSymbol (shiftedFreeFiltration K σ shift) (shift i)
        ⟨Pi.single i 1, shiftedFreeFiltration_pi_single_one_mem i⟩⟩ := by
  change shiftedFreeHom K σ shift (Pi.single i 1) = _
  rw [shiftedFreeHom_pi_single, one_smul, shiftedFreeBasisVec]

/-- Explicit coordinate formula for `(gradedAssocShiftedFreeEquiv K σ shift).symm` on a
homogeneous module symbol. -/
theorem gradedAssocShiftedFreeEquiv_symm_moduleSymbol {p : ℕ}
    (w : shiftedFreeFiltration K σ shift p) (i : Fin r) :
    (gradedAssocShiftedFreeEquiv K σ shift).symm
        ⟨moduleSymbol (shiftedFreeFiltration K σ shift) p w⟩ i =
      if hi : shift i ≤ p then
        (associatedGradedBernsteinEquiv K σ).symm
          (symbol (bernsteinFiltration K σ) (p - shift i) ⟨w.1 i, by simpa [hi] using w.2 i⟩)
      else 0 := by
  have h : (gradedAssocShiftedFreeEquiv K σ shift).symm
      ⟨moduleSymbol (shiftedFreeFiltration K σ shift) p w⟩ = shiftedFreeInvVec K σ shift w :=
    (gradedAssocShiftedFreeEquiv K σ shift).symm_apply_eq.mpr
      (shiftedFreeHom_shiftedFreeInvVec K σ shift w).symm
  exact congrFun h i

/-- Graded degree-preservation equivalence for `gradedAssocShiftedFreeEquiv`. -/
theorem gradedAssocShiftedFreeEquiv_mem_iff (c : ℤ) (v : Fin r → MvPolynomial (σ ⊕ σ) K) :
    (∀ i : Fin r, v i ∈ gradedZPiece K (σ ⊕ σ) (c - (shift i : ℤ))) ↔
      gradedAssocShiftedFreeEquiv K σ shift v ∈
        gradedAssocZPiece K σ (shiftedFreeFiltration K σ shift) c := by
  refine ⟨fun hv ↦ ?_, fun hev i ↦ ?_⟩
  · change ∑ i : Fin r, v i • shiftedFreeBasisVec K σ shift i ∈ _
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsm := SetLike.GradedSMul.smul_mem (hv i) ((mem_zpiece_nat_iff K σ
      (shiftedFreeFiltration K σ shift)).mpr ⟨modulePrincipalSymbol _ (shift i)
        ⟨Pi.single i 1, shiftedFreeFiltration_pi_single_one_mem i⟩, rfl⟩)
    rwa [vadd_eq_add, sub_add_cancel] at hsm
  · have hcoord (d : ℕ) (hd : (d : ℤ) ≠ c - (shift i : ℤ)) :
        (associatedGradedBernsteinEquiv K σ (v i)) d = 0 := by
      have hne : (gradedAssocShiftedFreeEquiv K σ shift v).1 (d + shift i) = 0 := by
        rcases lt_or_ge c 0 with hc | hc
        · rw [gradedAssocZPiece_of_neg K σ _ hc, Submodule.mem_bot] at hev; simp [hev]
        · lift c to ℕ using hc; obtain ⟨u, hu⟩ := (mem_zpiece_nat_iff K σ _).1 hev
          rw [hu, DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne c (d + shift i) u (by omega)
      rw [← Nat.add_sub_cancel d (shift i),
        ← coordProj_shiftedFreeHom K σ shift (Nat.le_add_left (shift i) d)]
      change coordProj K σ shift _ ((gradedAssocShiftedFreeEquiv K σ shift v).1 (d + shift i)) = 0
      rw [hne, map_zero]
    rcases lt_or_ge (c - (shift i : ℤ)) 0 with hci | hci
    · have hzero : associatedGradedBernsteinEquiv K σ (v i) = 0 := by
        ext d; rw [DirectSum.zero_apply]; exact hcoord d (by omega)
      rw [(associatedGradedBernsteinEquiv K σ).injective (hzero.trans (map_zero _).symm)]
      exact zero_mem _
    · lift c - (shift i : ℤ) to ℕ using hci with d hd
      have hrange : associatedGradedBernsteinEquiv K σ (v i) ∈ LinearMap.range
          (DirectSum.lof K ℕ (GradedPiece (bernsteinFiltration K σ)) d) := by
        refine ⟨(associatedGradedBernsteinEquiv K σ (v i)) d, ?_⟩
        ext m; rw [DirectSum.lof_eq_of]; by_cases hmd : d = m
        · subst hmd; rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne d m _ (Ne.symm hmd), hcoord m (by omega)]
      rw [← map_homogeneousSubmodule_associatedGradedBernsteinEquiv K σ d] at hrange
      obtain ⟨p, hp, hpe⟩ := hrange
      rw [(associatedGradedBernsteinEquiv K σ).injective hpe.symm, gradedZPiece_natCast]
      exact hp

/-- `GradedAssocMod K σ (shiftedFreeFiltration K σ shift)` is projective. -/
instance instModuleProjectiveGradedAssocShiftedFree :
    Module.Projective (MvPolynomial (σ ⊕ σ) K)
      (GradedAssocMod K σ (shiftedFreeFiltration K σ shift)) :=
  Module.Projective.of_equiv' (gradedAssocShiftedFreeEquiv K σ shift)
end ShiftedFreeEquiv

/-! ### Section 3: Strict filtered lifting and length-`2n` free resolutions -/
section StrictFilteredResolutions

section StrictGradedHelpers
variable {R A M N Q : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
  {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N} {ΓQ : ℕ → Submodule R Q}
  [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
  [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)]
  [IsModuleFiltration F (prev F) ΓQ (modulePrev ΓQ)]

private lemma surjective_mapAssoc_of_strict {f : M →ₗ[A] N} (hf : IsFilteredLinearMap ΓM ΓN f)
    (hstrict : ∀ n, (ΓM n).map (f.restrictScalars R) = ΓN n) :
    Function.Surjective (mapAssociatedGradedModule F hf) := by
  intro y; induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ h₁ h₂ => rcases h₁ with ⟨x₁, rfl⟩; rcases h₂ with ⟨x₂, rfl⟩; exact ⟨x₁ +
    x₂, map_add _ _ _⟩
  | of n v =>
    obtain ⟨q, rfl⟩ := modulePrincipalSymbol_surjective ΓN n v
    obtain ⟨m, hm, hfm⟩ := show q.1 ∈ (ΓM n).map (f.restrictScalars R) from (hstrict n).symm ▸ q.2
    refine ⟨moduleSymbol ΓM n ⟨m, hm⟩, ?_⟩
    rw [mapAssociatedGradedModule_moduleSymbol, ← DirectSum.lof_eq_of R, lof_modulePrincipalSymbol]
    exact congrArg (moduleSymbol ΓN n) (Subtype.ext hfm)

private lemma exact_mapAssoc_pullback_of_strict {ι : N →ₗ[A] M} {π : M →ₗ[A] Q}
    (hexact : Function.Exact ι π) (hπ : IsFilteredLinearMap ΓM ΓQ π)
    (hstrict : ∀ n, (ΓM n).map (π.restrictScalars R) = ΓQ n) :
    Function.Exact (mapAssociatedGradedModule F (isFilteredLinearMap_pullback ΓM ι))
      (mapAssociatedGradedModule F hπ) := by
  have heq : ΓQ = pushforwardModuleFiltration ΓM π :=
    funext fun n ↦ (hstrict n).symm.trans (pushforwardModuleFiltration_def ΓM π n).symm
  revert ‹IsModuleFiltration F (prev F) ΓQ (modulePrev ΓQ)› hπ
  rw [heq]; intro _ _; exact exact_mapAssociatedGradedModule_pullback_pushforward F ΓM hexact

private lemma bijective_of_bijective_mapAssoc [IsExhaustiveModule ΓM] [IsExhaustiveModule ΓN]
    {f : M →ₗ[A] N} (hf : IsFilteredLinearMap ΓM ΓN f)
    (hbij : Function.Bijective (mapAssociatedGradedModule F hf)) :
    Function.Bijective f ∧ ∀ n : ℕ, (ΓM n).map (f.restrictScalars R) = ΓN n := by
  have hmap (n : ℕ) : (ΓM n).map (f.restrictScalars R) = ΓN n := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun a ha ↦
      (isFilteredLinearMap_iff ΓM ΓN f).mp hf n ha) ?_
    have hsurj (k) : Function.Surjective (mapGradedModulePiece hf k) := fun v ↦
      let ⟨x, hx⟩ := hbij.2 (DirectSum.lof R ℕ _ k v)
      ⟨x k, by rw [← mapAssociatedGradedModule_apply_deg F hf x k, hx, DirectSum.lof_eq_of,
        DirectSum.of_eq_same]⟩
    induction n with
    | zero =>
      intro b hb; obtain ⟨u, hu⟩ := hsurj 0 (modulePrincipalSymbol ΓN 0 ⟨b, hb⟩)
      obtain ⟨a, rfl⟩ := modulePrincipalSymbol_surjective ΓM 0 u
      rw [mapGradedModulePiece_principalSymbol, ← sub_eq_zero, ← map_sub,
        modulePrincipalSymbol_eq_zero_iff, modulePrev_zero, Submodule.mem_bot] at hu
      exact ⟨a.1, a.2, sub_eq_zero.mp hu⟩
    | succ n ih =>
      intro b hb; obtain ⟨u, hu⟩ := hsurj (n + 1) (modulePrincipalSymbol ΓN (n + 1) ⟨b, hb⟩)
      obtain ⟨a₁, rfl⟩ := modulePrincipalSymbol_surjective ΓM (n + 1) u
      rw [mapGradedModulePiece_principalSymbol, ← sub_eq_zero, ← map_sub,
        modulePrincipalSymbol_eq_zero_iff, modulePrev_succ] at hu
      obtain ⟨a₀, ha₀, ha₀_eq⟩ := ih (by simpa [neg_sub] using (ΓN n).neg_mem hu)
      refine ⟨a₁.1 + a₀, (ΓM (n + 1)).add_mem a₁.2 (moduleMono ΓM (Nat.le_succ n) ha₀), ?_⟩
      change f (a₁.1 + a₀) = b; rw [map_add, show f a₀ = b - f a₁.1 from ha₀_eq, add_sub_cancel]
  have hrefl (k : ℕ) ⦃x : M⦄ (hx : x ∈ ΓM k) (hprev : f x ∈ modulePrev ΓN k)
    : x ∈ modulePrev ΓM k :=
    (moduleSymbol_eq_zero_iff ΓM ⟨x, hx⟩).mp (hbij.1 (by
      rw [mapAssociatedGradedModule_moduleSymbol, map_zero, moduleSymbol_eq_zero_iff]; exact hprev))
  have hbot : ∀ (d : ℕ) ⦃x : M⦄, x ∈ ΓM d → f x = 0 → x = 0 := fun d ↦ by
    induction d with
    | zero => intro x hx h0; simpa [modulePrev_zero] using hrefl 0 hx (by simp [h0])
    | succ d ih =>
      intro x hx h0; exact ih (by simpa [modulePrev_succ] using hrefl (d + 1) hx (by simp [h0])) h0
  have hinj : Function.Injective f := fun x₁ x₂ heq ↦ sub_eq_zero.mp <| by
    obtain ⟨n₁, hn₁⟩ := exists_mem_module ΓM x₁; obtain ⟨n₂, hn₂⟩ := exists_mem_module ΓM x₂
    exact hbot (max n₁ n₂) ((ΓM _).sub_mem (moduleMono ΓM (le_max_left _ _) hn₁)
      (moduleMono ΓM (le_max_right _ _) hn₂)) (by rw [map_sub, heq, sub_self])
  exact ⟨⟨hinj, fun b ↦ let ⟨n, hn⟩ := exists_mem_module ΓN b
    let ⟨a, _, ha⟩ := Submodule.mem_map.mp (hmap n ▸ hn); ⟨a, ha⟩⟩, hmap⟩
end StrictGradedHelpers

section EvalShiftedFree
variable (K σ : Type*) {M : Type*} [CommRing K] [AddCommGroup M] [Module (WeylAlgebra K σ) M]
  {r : ℕ}

private noncomputable def evalShiftedFree (y : Fin r → M) :
    (Fin r → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] M where
  toFun v := ∑ i : Fin r, v i • y i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

private lemma isFiltered_evalShiftedFree [Module K M] (Γ : ℕ → Submodule K M)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]
    {shift : Fin r → ℕ} (y : ∀ i : Fin r, Γ (shift i)) :
    IsFilteredLinearMap (shiftedFreeFiltration K σ shift) Γ
      (evalShiftedFree K σ (fun i ↦ (y i).1)) := by
  rw [isFilteredLinearMap_iff]; intro n v hv; change ∑ i : Fin r, v i • (y i).1 ∈ Γ n
  refine (Γ n).sum_mem fun i _ ↦ ?_; have hvi := hv i; by_cases hi : shift i ≤ n
  · simp only [hi, ↓reduceIte] at hvi
    simpa [Nat.sub_add_cancel hi] using SetLike.GradedSMul.smul_mem hvi (y i).2
  · simp only [hi, ↓reduceIte] at hvi; rw [hvi, zero_smul]; exact zero_mem _

private lemma evalShiftedFree_pi_single (y : Fin r → M) (i : Fin r) (a : WeylAlgebra K σ) :
    evalShiftedFree K σ y (Pi.single i a) = a • y i := by
  change ∑ j : Fin r, (Pi.single i a : Fin r → WeylAlgebra K σ) j • y j = a • y i
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]
end EvalShiftedFree

/-- **Strict filtered free surjection**: every good Bernstein filtration `Γ` on `N` admits a strict
filtered free surjection whose kernel carries a good filtration and gives a graded exact seq. -/
theorem exists_strict_filtered_free_surjection {K σ N : Type*} [CommRing K] [IsDomain K]
    [CharZero K] [IsNoetherianRing K] [Finite σ] [AddCommGroup N] [Module K N]
    [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N] (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]
    (hgood : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) :
    ∃ (r : ℕ) (shift : Fin r → ℕ) (π : (Fin r → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] N)
      (hπ : IsFilteredLinearMap (shiftedFreeFiltration K σ shift) Γ π),
      Function.Surjective π ∧
      (∀ m : ℕ, (shiftedFreeFiltration K σ shift m).map (π.restrictScalars K) = Γ m) ∧
      IsGoodModuleFiltration (bernsteinFiltration K σ)
        (subspaceFiltration (shiftedFreeFiltration K σ shift) (LinearMap.ker π)) ∧
      Function.Injective (mapGradedAssocMod K σ
        (isFilteredLinearMap_pullback (shiftedFreeFiltration K σ shift)
          (LinearMap.ker π).subtype)) ∧
      Function.Exact (mapGradedAssocMod K σ
        (isFilteredLinearMap_pullback (shiftedFreeFiltration K σ shift) (LinearMap.ker π).subtype))
        (mapGradedAssocMod K σ hπ) ∧ Function.Surjective (mapGradedAssocMod K σ hπ) := by
  let B := bernsteinFiltration K σ; have hex := ((isGoodModuleFiltration_iff B Γ).mp hgood).1
  obtain ⟨r, shift, m, hgen⟩ := (isGoodModuleFiltration_iff_exists_generators B Γ).mp hgood
  let F := shiftedFreeFiltration K σ shift; let π := evalShiftedFree K σ (fun i ↦ (m i).1)
  have hπ := isFiltered_evalShiftedFree K σ Γ m
  have hstrict (n : ℕ) : (F n).map (π.restrictScalars K) = Γ n := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun _ hv ↦
      (isFilteredLinearMap_iff _ _ π).mp hπ n hv) ?_
    rw [hgen n]; refine iSup₂_le fun i hi ↦ Submodule.map_le_iff_le_comap.mpr fun a ha ↦
      ⟨Pi.single i a, (Nat.sub_add_cancel hi) ▸
        pi_single_mem (shift := shift) (i := i) ha, evalShiftedFree_pi_single K σ _ i a⟩
  have hsurj : Function.Surjective π := fun y ↦ by
    obtain ⟨n, hn⟩ := exists_mem_module Γ y; rw [← hstrict n, Submodule.mem_map] at hn
    obtain ⟨v, _, hv⟩ := hn; exact ⟨v, hv⟩
  have hexact : Function.Exact (LinearMap.ker π).subtype π := fun x ↦
    ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, hyx⟩ ↦ hyx ▸ hy⟩
  refine ⟨r, shift, π, hπ, hsurj, hstrict, isGoodModuleFiltration_subspace
    (isGoodModuleFiltration_shiftedFreeFiltration K σ shift) (LinearMap.ker π), ?_, ?_, ?_⟩
  · rw [injective_mapGradedAssocMod_iff]; exact injective_mapAssociatedGradedModule_subspace B _ _
  · rw [exact_mapGradedAssocMod_iff]
    exact exact_mapAssoc_pullback_of_strict B hexact hπ hstrict
  · rw [surjective_mapGradedAssocMod_iff]; exact surjective_mapAssoc_of_strict B hπ hstrict

/-- A strictly filtered free resolution of length at most `2 * Fintype.card σ`. -/
structure StrictBernsteinFreeResolution (K σ : Type*) [CommRing K] [Fintype σ]
    {N : Type*} [AddCommGroup N] [Module K N] [Module (WeylAlgebra K σ) N]
    [IsScalarTower K (WeylAlgebra K σ) N] (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ)
      (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)] where
  /-- Free rank at homological degree `j`. -/ rank : ℕ → ℕ
  /-- Vanishing above `2 * Fintype.card σ`. -/
  rank_eq_zero : ∀ j, 2 * Fintype.card σ < j → rank j = 0
  /-- Degree shifts at homological degree `j`. -/ shift : ∀ j : ℕ, Fin (rank j) → ℕ
  /-- Augmentation surjection onto `N`. -/
  aug : (Fin (rank 0) → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] N
  /-- Differentials `F_{j+1} → F_j`. -/
  diff : ∀ j,
    (Fin (rank (j + 1)) → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] (Fin (rank j) → WeylAlgebra K σ)
  /-- Surjectivity of `aug`. -/ surjective_aug : Function.Surjective aug
  /-- Exactness at degree `0`. -/ exact_zero : Function.Exact (diff 0) aug
  /-- Exactness at degree `j + 1`. -/ exact_succ : ∀ j : ℕ, Function.Exact (diff (j + 1)) (diff j)
  /-- Filtration compatibility of `aug`. -/
  isFiltered_aug : IsFilteredLinearMap (shiftedFreeFiltration K σ (shift 0)) Γ aug
  /-- Filtration compatibility of `diff j`. -/
  isFiltered_diff : ∀ j : ℕ, IsFilteredLinearMap
    (shiftedFreeFiltration K σ (shift (j + 1))) (shiftedFreeFiltration K σ (shift j)) (diff j)
  /-- Surjectivity of `gr(aug)`. -/
  surjective_graded_aug : Function.Surjective (mapGradedAssocMod K σ isFiltered_aug)
  /-- Exactness of `gr(diff 0)` and `gr(aug)`. -/
  exact_graded_zero : Function.Exact (mapGradedAssocMod K σ (isFiltered_diff 0))
    (mapGradedAssocMod K σ isFiltered_aug)
  /-- Exactness of `gr(diff (j + 1))` and `gr(diff j)`. -/
  exact_graded_succ : ∀ j : ℕ, Function.Exact
    (mapGradedAssocMod K σ (isFiltered_diff (j + 1))) (mapGradedAssocMod K σ (isFiltered_diff j))

/-- Free ranks vanish at all indices `2 * Fintype.card σ + 1 + k`. -/
theorem StrictBernsteinFreeResolution.rank_two_mul_card_add_one_add {K σ N : Type*} [CommRing K]
    [Fintype σ] [AddCommGroup N] [Module K N] [Module (WeylAlgebra K σ) N]
    [IsScalarTower K (WeylAlgebra K σ) N] {Γ : ℕ → Submodule K N}
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]
    (R : StrictBernsteinFreeResolution K σ Γ) (k : ℕ) : R.rank (2 * Fintype.card σ + 1 + k) = 0 :=
  R.rank_eq_zero _ (by omega)

section ExistenceOfResolution
open CategoryTheory CategoryTheory.Abelian

private lemma exists_strict_filtered_free_iso_of_pd_zero.{u₁, u₂, w, v} {K : Type u₁} {σ : Type u₂}
    {M : Type w} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (ΓM : ℕ → Submodule K M)
    [IsModuleFiltration (bernsteinFiltration K σ)
      (prev (bernsteinFiltration K σ)) ΓM (modulePrev ΓM)]
    (hgood : IsGoodModuleFiltration (bernsteinFiltration K σ) ΓM)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of (MvPolynomial (σ ⊕ σ) K)
      (ULift.{max u₁ u₂ v, w} (GradedAssocMod K σ ΓM))) 0) :
    ∃ (r : ℕ) (shift : Fin r → ℕ) (π : (Fin r → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] M)
      (hπ : IsFilteredLinearMap (shiftedFreeFiltration K σ shift) ΓM π),
      Function.Bijective π ∧ Function.Bijective (mapGradedAssocMod K σ hπ) := by
  let S := MvPolynomial (σ ⊕ σ) K
  let _ : Small.{max u₁ u₂ w v} S := small_max.{max w v, max u₁ u₂} S
  let _ : Projective (ModuleCat.of S (ULift.{max u₁ u₂ v, w} (GradedAssocMod K σ ΓM))) :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr hpd
  let _ : Module.Projective S (ULift.{max u₁ u₂ v, w} (GradedAssocMod K σ ΓM)) :=
    ModuleCat.projective_of_module_projective (ModuleCat.of S _)
  have _ : Module.Projective S (GradedAssocMod K σ ΓM) := Module.Projective.of_ulift
  have hex := ((isGoodModuleFiltration_iff (bernsteinFiltration K σ) ΓM).mp hgood).1
  have _ : Module.Finite S (GradedAssocMod K σ ΓM) := instModuleFiniteGradedAssocMod K σ ΓM hgood
  obtain ⟨r, shift, e, he⟩ := exists_linearEquiv_free_of_graded_projective (τ := σ ⊕ σ)
    (gradedAssocZPiece K σ ΓM) (fun c hc ↦ gradedAssocZPiece_of_neg K σ ΓM hc)
  have hlift (i : Fin r) : ∃ y : ΓM (shift i),
      (⟨moduleSymbol ΓM (shift i) y⟩ : GradedAssocMod K σ ΓM) = e (Pi.single i 1) := by
    obtain ⟨u, hu⟩ := (mem_zpiece_nat_iff K σ ΓM).mp <|
      (he (shift i : ℤ) (Pi.single i 1)).mp fun j ↦ by
        by_cases hji : j = i
        · subst hji; rw [Pi.single_eq_same, sub_self, gradedZPiece_zero]
          exact Submodule.subset_span rfl
        · rw [Pi.single_eq_of_ne hji]; exact zero_mem _
    obtain ⟨y, rfl⟩ := modulePrincipalSymbol_surjective ΓM (shift i) u; exact ⟨y, hu.symm⟩
  choose y hy using hlift; let π := evalShiftedFree K σ (fun i ↦ (y i).1)
  have hπ := isFiltered_evalShiftedFree K σ ΓM y
  have hcomp : (mapGradedAssocMod K σ hπ).comp (gradedAssocShiftedFreeEquiv K σ shift).toLinearMap =
      e.toLinearMap := LinearMap.pi_ext' fun i ↦ LinearMap.ext fun p ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show LinearMap.single S (fun _ : Fin r ↦ S) i p = p • (Pi.single i 1 : Fin r → S) by
        ext j; by_cases hji : j = i <;> simp [hji],
      map_smul, map_smul, map_smul, LinearEquiv.coe_toLinearMap,
      gradedAssocShiftedFreeEquiv_pi_single, mapGradedAssocMod_moduleSymbol]
    congr 1; exact (GradedAssocMod.ext (moduleSymbol_congr_deg rfl _ _
      (by simpa using evalShiftedFree_pi_single K σ (fun j ↦ (y j).1) i 1))).trans (hy i)
  have hgr_bij : Function.Bijective (mapGradedAssocMod K σ hπ) := by
    rw [show mapGradedAssocMod K σ hπ =
        e.toLinearMap.comp (gradedAssocShiftedFreeEquiv K σ shift).symm.toLinearMap
      from by rw [← hcomp, LinearMap.comp_assoc]; ext x; simp]
    exact e.bijective.comp (gradedAssocShiftedFreeEquiv K σ shift).symm.bijective
  obtain ⟨hbij, _⟩ := bijective_of_bijective_mapAssoc (bernsteinFiltration K σ) hπ
    ⟨(injective_mapGradedAssocMod_iff K σ hπ).mp hgr_bij.1,
      (surjective_mapGradedAssocMod_iff K σ hπ).mp hgr_bij.2⟩
  exact ⟨r, shift, π, hπ, hbij, hgr_bij⟩

private noncomputable def resolutionOfBijective {K σ M : Type*} [CommRing K] [Fintype σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (ΓM : ℕ → Submodule K M)
    [IsModuleFiltration (bernsteinFiltration K σ)
      (prev (bernsteinFiltration K σ)) ΓM (modulePrev ΓM)]
    (r : ℕ) (shift : Fin r → ℕ) (π : (Fin r → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] M)
    (hπ : IsFilteredLinearMap (shiftedFreeFiltration K σ shift) ΓM π)
    (hbij : Function.Bijective π) (hgr_bij : Function.Bijective (mapGradedAssocMod K σ hπ)) :
    StrictBernsteinFreeResolution K σ ΓM where
  rank | 0 => r | _ + 1 => 0; rank_eq_zero j hj := by cases j with | zero => omega | succ _ => rfl
  shift | 0 => shift | _ + 1 => Fin.elim0; aug := π; diff _ := 0; surjective_aug := hbij.2
  exact_zero x := ⟨fun hx ↦ ⟨0, by simp [hbij.1 (hx.trans (map_zero π).symm)]⟩,
    fun ⟨_, hy⟩ ↦ by subst hy; simp⟩
  exact_succ _ x := ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun ⟨_, hy⟩ ↦ by subst hy; simp⟩
  isFiltered_aug := hπ; isFiltered_diff _ :=
    (isFilteredLinearMap_iff _ _ 0).mpr fun _ _ _ ↦ zero_mem _
  surjective_graded_aug := hgr_bij.2
  exact_graded_zero x := ⟨fun hx ↦ ⟨0, by
    rw [mapGradedAssocMod_zero, hgr_bij.1 (hx.trans (map_zero _).symm)]⟩,
    fun ⟨_, hy⟩ ↦ by rw [← hy, mapGradedAssocMod_zero, map_zero]⟩
  exact_graded_succ _ x := ⟨fun _ ↦ ⟨0, by
    rw [mapGradedAssocMod_zero]; refine GradedAssocMod.ext <| DirectSum.ext fun n ↦ ?_
    obtain ⟨w, hw⟩ := modulePrincipalSymbol_surjective _ n (x.1 n)
    rw [← hw, show w = 0 from Subtype.ext (Subsingleton.elim _ _), map_zero]; rfl⟩,
    fun ⟨_, hy⟩ ↦ by rw [← hy, mapGradedAssocMod_zero]⟩

private noncomputable def prependResolution {K σ M : Type*} [CommRing K] [Fintype σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {ΓM : ℕ → Submodule K M}
    [IsModuleFiltration (bernsteinFiltration K σ)
      (prev (bernsteinFiltration K σ)) ΓM (modulePrev ΓM)]
    {r₀ : ℕ} {shift₀ : Fin r₀ → ℕ} {π₀ : (Fin r₀ → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] M}
    (hπ₀ : IsFilteredLinearMap (shiftedFreeFiltration K σ shift₀) ΓM π₀)
    (hπ₀_surj : Function.Surjective π₀)
    (hι_inj : Function.Injective (mapGradedAssocMod K σ (isFilteredLinearMap_pullback
      (shiftedFreeFiltration K σ shift₀) (LinearMap.ker π₀).subtype)))
    (hgr_exact : Function.Exact (mapGradedAssocMod K σ (isFilteredLinearMap_pullback
      (shiftedFreeFiltration K σ shift₀) (LinearMap.ker π₀).subtype)) (mapGradedAssocMod K σ hπ₀))
    (hgr_surj : Function.Surjective (mapGradedAssocMod K σ hπ₀))
    (R' : StrictBernsteinFreeResolution K σ
      (subspaceFiltration (shiftedFreeFiltration K σ shift₀) (LinearMap.ker π₀)))
    (hr' : ∀ j : ℕ, 2 * Fintype.card σ < j + 1 → R'.rank j = 0) :
    StrictBernsteinFreeResolution K σ ΓM where
  rank | 0 => r₀ | j + 1 => R'.rank j
  rank_eq_zero j hj := by cases j with | zero => omega | succ j => exact hr' j hj
  shift | 0 => shift₀ | j + 1 => R'.shift j
  aug := π₀; diff | 0 => (LinearMap.ker π₀).subtype.comp R'.aug | j + 1 => R'.diff j
  surjective_aug := hπ₀_surj
  exact_zero x := ⟨fun hx ↦ let ⟨y, hy⟩ := R'.surjective_aug ⟨x, hx⟩; ⟨y, congrArg Subtype.val hy⟩,
    fun ⟨y, hy⟩ ↦ hy ▸ (R'.aug y).2⟩
  exact_succ j := match j with
    | 0 => fun x ↦ ⟨fun hx ↦ (R'.exact_zero x).1 (Subtype.ext hx),
      fun ⟨y, hy⟩ ↦ by change (LinearMap.ker π₀).subtype (R'.aug x) = 0
                       rw [(R'.exact_zero x).2 ⟨y, hy⟩, map_zero]⟩
    | j + 1 => R'.exact_succ j
  isFiltered_aug := hπ₀
  isFiltered_diff j := match j with
    | 0 => (isFilteredLinearMap_pullback
        (shiftedFreeFiltration K σ shift₀) (LinearMap.ker π₀).subtype).comp R'.isFiltered_aug
    | j + 1 => R'.isFiltered_diff j
  surjective_graded_aug := hgr_surj
  exact_graded_zero := by
    rw [mapGradedAssocMod_comp K σ (isFilteredLinearMap_pullback _ _) R'.isFiltered_aug]
    intro b; refine ⟨fun hb ↦ ?_, fun ⟨y, hy⟩ ↦ (hgr_exact b).2 ⟨mapGradedAssocMod K σ _ y, hy⟩⟩
    obtain ⟨z, hz⟩ := (hgr_exact b).1 hb; obtain ⟨y, hy⟩ := R'.surjective_graded_aug z
    exact ⟨y, by simp [hy, hz]⟩
  exact_graded_succ j := match j with
    | 0 => by
      rw [mapGradedAssocMod_comp K σ (isFilteredLinearMap_pullback _ _) R'.isFiltered_aug]
      intro b; refine ⟨fun hb ↦ (R'.exact_graded_zero b).1 (hι_inj (hb.trans (map_zero _).symm)),
        fun ⟨y, hy⟩ ↦ by simp [(R'.exact_graded_zero b).2 ⟨y, hy⟩]⟩
    | j + 1 => R'.exact_graded_succ j

private lemma pd_step_ulift.{v, uS, w₁, w₂, w₃} {S : Type uS} [Ring S]
    {Q₁ : Type w₁} {Q₂ : Type w₂} {Q₃ : Type w₃} [AddCommGroup Q₁] [Module S Q₁]
    [AddCommGroup Q₂] [Module S Q₂] [Module.Projective S Q₂] [AddCommGroup Q₃] [Module S Q₃]
    {f : Q₁ →ₗ[S] Q₂} {g : Q₂ →ₗ[S] Q₃} (hf : Function.Injective f) (hex : Function.Exact f g)
    (hg : Function.Surjective g) {d : ℕ}
    (hpd₃ : HasProjectiveDimensionLE (ModuleCat.of S (ULift.{max v w₁ w₂ w₃, w₃} Q₃)) (d + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of S (ULift.{max v w₁ w₂ w₃, w₁} Q₁)) d := by
  let e₁ : ULift.{max v w₁ w₂ w₃, w₁} Q₁ ≃ₗ[S] Q₁ := ULift.moduleEquiv
  let e₂ : ULift.{max v w₁ w₂ w₃, w₂} Q₂ ≃ₗ[S] Q₂ := ULift.moduleEquiv
  let e₃ : ULift.{max v w₁ w₂ w₃, w₃} Q₃ ≃ₗ[S] Q₃ := ULift.moduleEquiv
  let f' := e₂.symm.toLinearMap.comp (f.comp e₁.toLinearMap)
  let g' := e₃.symm.toLinearMap.comp (g.comp e₂.toLinearMap)
  have hcomp : g'.comp f' = 0 :=
    LinearMap.ext fun x ↦ by simp [f', g', hex.apply_apply_eq_zero (e₁ x)]
  let sc : ShortComplex (ModuleCat.{max v w₁ w₂ w₃} S) :=
    ShortComplex.mk (ModuleCat.ofHom f') (ModuleCat.ofHom g') (ModuleCat.hom_ext hcomp)
  have hex' : Function.Exact sc.f sc.g := fun x ↦ by
    constructor
    · intro hx; obtain ⟨y, hy⟩ := (hex (e₂ x)).mp (e₃.symm.injective (by simpa [sc, g'] using hx))
      exact ⟨e₁.symm y, e₂.injective (by simpa [sc, f'] using hy)⟩
    · rintro ⟨y, hy⟩; rw [← hy]; exact LinearMap.congr_fun hcomp y
  have hsc : sc.ShortExact := ModuleCat.shortComplex_shortExact sc hex'
    (e₂.symm.injective.comp (hf.comp e₁.injective))
      (e₃.symm.surjective.comp (hg.comp e₂.surjective))
  have _ : Module.Projective S (ULift.{max v w₁ w₂ w₃, w₂} Q₂) :=
    Module.Projective.of_equiv' e₂.symm
  have _ : Projective sc.X₂ := ModuleCat.projective_of_categoryTheory_projective _
  exact (hsc.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp hpd₃

private lemma exists_strictResolution_of_pd_le.{u₁, u₂, u₃} {K : Type u₁} {σ : Type u₂}
    [Field K] [CharZero K] [Fintype σ] :
    ∀ (d : ℕ) (_ : d ≤ 2 * Fintype.card σ) (M : Type (max u₁ u₂)) [AddCommGroup M] [Module K M]
      [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (ΓM : ℕ → Submodule K M)
      [IsModuleFiltration (bernsteinFiltration K σ)
        (prev (bernsteinFiltration K σ)) ΓM (modulePrev ΓM)]
      (_ : IsGoodModuleFiltration (bernsteinFiltration K σ) ΓM)
      (_ : HasProjectiveDimensionLE (ModuleCat.of (MvPolynomial (σ ⊕ σ) K)
        (ULift.{max u₁ u₂ u₃, max u₁ u₂} (GradedAssocMod K σ ΓM))) d),
      ∃ R : StrictBernsteinFreeResolution K σ ΓM, ∀ j : ℕ, d < j → R.rank j = 0 := by
  intro d; induction d with
  | zero =>
    intro _ M _ _ _ _ ΓM _ hgood hpd
    obtain ⟨r, shift, π, hπ, hbij, hgr_bij⟩ :=
      exists_strict_filtered_free_iso_of_pd_zero.{u₁, u₂, max u₁ u₂, u₃} ΓM hgood hpd
    exact ⟨resolutionOfBijective ΓM r shift π hπ hbij hgr_bij,
      fun j hj ↦ by cases j with | zero => omega | succ _ => rfl⟩
  | succ d ih =>
    intro hd M _ _ _ _ ΓM _ hgood hpd
    obtain ⟨r₀, shift₀, π₀, hπ₀, hπ₀_surj, _, hgood_ker, hι_inj, hgr_exact, hgr_surj⟩ :=
      exists_strict_filtered_free_surjection ΓM hgood
    have hpd₁ := pd_step_ulift.{max u₁ u₂ u₃} hι_inj hgr_exact hgr_surj hpd
    obtain ⟨R', hr'⟩ := ih (by omega) (LinearMap.ker π₀) _ hgood_ker hpd₁
    exact ⟨prependResolution hπ₀ hπ₀_surj hι_inj hgr_exact hgr_surj R'
      (fun j hj ↦ hr' j (by omega)),
        fun j hj ↦ by cases j with | zero => omega | succ k => exact hr' k (by omega)⟩

/-- **Existence of length-`2n` strictly filtered free resolutions**. -/
theorem exists_strictBernsteinFreeResolution.{u₁, u₂, u₃} (K : Type u₁) (σ : Type u₂)
    {N : Type u₃} [Field K] [CharZero K] [Fintype σ] [AddCommGroup N] [Module K N]
    [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N] (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]
    (hgood : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) :
    Nonempty (StrictBernsteinFreeResolution K σ Γ) := by
  let S := MvPolynomial (σ ⊕ σ) K
  let _ : Small.{max u₁ u₂ u₃} S := small_max.{u₃, max u₁ u₂} S
  have hpd0 : HasProjectiveDimensionLE
      (ModuleCat.of S (ULift.{max u₁ u₂ u₃, u₃} (GradedAssocMod K σ Γ))) (2 * Fintype.card σ) := by
    rw [show 2 * Fintype.card σ = Fintype.card (σ ⊕ σ) by rw [Fintype.card_sum, two_mul]]
    exact hasProjectiveDimensionLE_poly (ModuleCat.of S _)
  cases hL : 2 * Fintype.card σ with
  | zero =>
    rw [hL] at hpd0
    obtain ⟨r, shift, π, hπ, hbij, hgr_bij⟩ :=
      exists_strict_filtered_free_iso_of_pd_zero.{u₁, u₂, u₃, u₃} Γ hgood hpd0
    exact ⟨resolutionOfBijective Γ r shift π hπ hbij hgr_bij⟩
  | succ d =>
    rw [hL] at hpd0
    obtain ⟨r₀, shift₀, π₀, hπ₀, hπ₀_surj, _, hgood_ker, hι_inj, hgr_exact, hgr_surj⟩ :=
      exists_strict_filtered_free_surjection Γ hgood
    have hpd₁ := pd_step_ulift.{max u₁ u₂ u₃} hι_inj hgr_exact hgr_surj hpd0
    obtain ⟨R', hr'⟩ := exists_strictResolution_of_pd_le.{u₁, u₂, u₃} d (by omega)
      (LinearMap.ker π₀) _ hgood_ker hpd₁
    exact ⟨prependResolution hπ₀ hπ₀_surj hι_inj hgr_exact hgr_surj R'
      (fun j hj ↦ hr' j (by omega))⟩

private lemma pd_of_free_resolution.{u, w} {A : Type u} [Ring A] :
    ∀ (k : ℕ) (M : Type w) [AddCommGroup M] [Module A M] (F : ℕ → Type u)
      [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)] [∀ i, Module.Projective A (F i)]
      [∀ i, Small.{w} (F i)] (aug : F 0 →ₗ[A] M) (diff : ∀ j, F (j + 1) →ₗ[A] F j),
      Function.Surjective aug → Function.Exact (diff 0) aug →
      (∀ j, Function.Exact (diff (j + 1)) (diff j)) → Subsingleton (F (k + 1)) →
      HasProjectiveDimensionLE (ModuleCat.of A M) k := by
  intro k; induction k with
  | zero =>
    intro M _ _ F _ _ _ _ aug diff haug hex0 _ hsub
    have hker := LinearMap.ker_eq_bot'.mpr fun x hx ↦ by
      obtain ⟨y, hy⟩ := (hex0 x).mp hx; rw [← hy, Subsingleton.elim y 0, map_zero]
    have _ : Module.Projective A M :=
      Module.Projective.of_equiv' (LinearEquiv.ofBijective aug ⟨LinearMap.ker_eq_bot.mp hker, haug⟩)
    have _ : Projective (ModuleCat.of A M) := ModuleCat.projective_of_categoryTheory_projective _
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | succ k ih =>
    intro M _ _ F _ _ _ _ aug diff haug hex0 hex hsub
    let e₀ : Shrink.{w} (F 0) ≃ₗ[A] F 0 := Shrink.linearEquiv.{w} A (F 0)
    have _ : Module.Projective A (Shrink.{w} (F 0)) := Module.Projective.of_equiv' e₀.symm
    rw [LinearMap.hasProjectiveDimensionLE_succ_iff_ker
      (f := aug.comp e₀.toLinearMap) (haug.comp e₀.surjective) k]
    let K₀ := LinearMap.ker (aug.comp e₀.toLinearMap)
    let aug' : F 1 →ₗ[A] K₀ :=
      { toFun := fun x ↦ ⟨e₀.symm (diff 0 x), by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            e₀.apply_symm_apply]; exact hex0.apply_apply_eq_zero x⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
    have haug' : Function.Surjective aug' := fun ⟨z, hz⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz
      obtain ⟨y, hy⟩ := (hex0 (e₀ z)).mp hz; exact ⟨y, Subtype.ext (by simp [aug', hy])⟩
    have hex0' : Function.Exact (diff 1) aug' := fun x ↦
      ⟨fun hx ↦ (hex 0 x).1 (e₀.symm.injective ((congrArg Subtype.val hx).trans (map_zero _).symm)),
       fun ⟨y, hy⟩ ↦ Subtype.ext (by
         change e₀.symm (diff 0 x) = 0; rw [(hex 0 x).2 ⟨y, hy⟩, map_zero])⟩
    exact ih K₀ (fun i ↦ F (i + 1)) aug' (fun i ↦ diff (i + 1)) haug' hex0'
      (fun i ↦ hex (i + 1)) hsub

/-- **Global projective dimension bound**: every finitely generated left `WeylAlgebra K σ`-module
`N` over a characteristic-zero field `K` and finite index set `σ` has projective dimension at most
`2 * Fintype.card σ`. -/
theorem hasProjectiveDimensionLE_two_mul_card.{u₁, u₂, w} {K : Type u₁} {σ : Type u₂} {N : Type w}
    [Field K] [CharZero K] [Fintype σ] [Small.{w} (WeylAlgebra K σ)]
    [AddCommGroup N] [Module (WeylAlgebra K σ) N] [Module.Finite (WeylAlgebra K σ) N] :
    HasProjectiveDimensionLE (ModuleCat.of (WeylAlgebra K σ) N) (2 * Fintype.card σ) := by
  let _ : Module K N := Module.compHom N (algebraMap K (WeylAlgebra K σ))
  let _ : IsScalarTower K (WeylAlgebra K σ) N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := WeylAlgebra K σ) (M := N)
  have hgood := isGoodModuleFiltration_stdModuleFiltration (bernsteinFiltration K σ) hs
  obtain ⟨R⟩ := exists_strictBernsteinFreeResolution K σ
    (stdModuleFiltration (bernsteinFiltration K σ) s) hgood
  have hsub : Subsingleton (Fin (R.rank (2 * Fintype.card σ + 1)) → WeylAlgebra K σ) := by
    rw [R.rank_eq_zero _ (Nat.lt_succ_self _)]; exact inferInstance
  exact pd_of_free_resolution (2 * Fintype.card σ) N
    (fun i ↦ Fin (R.rank i) → WeylAlgebra K σ) R.aug R.diff R.surjective_aug R.exact_zero
    R.exact_succ hsub
end ExistenceOfResolution
end StrictFilteredResolutions

/-! ### Section 4: Concrete `[Nontrivial]` witness on `WeylAlgebra ℚ (Fin 1)` -/
section ConcreteWitness
open CategoryTheory

/-- The cyclic polynomial module `A₁ ⧸ (∂)` over `WeylAlgebra ℚ (Fin 1)` is nontrivial. -/
theorem nontrivial_weylAlgebra_fin1_rat_quotient_D :
    Nontrivial (WeylAlgebra ℚ (Fin 1) ⧸
      Ideal.span ({D ℚ (0 : Fin 1)} : Set (WeylAlgebra ℚ (Fin 1)))) := by
  let I : Ideal (WeylAlgebra ℚ (Fin 1)) := Ideal.span ({D ℚ (0 : Fin 1)} : Set _)
  let φ := toPolynomialEndAlgHom ℚ (Fin 1)
  refine ⟨⟨Submodule.Quotient.mk 1, Submodule.Quotient.mk 0, fun h ↦ ?_⟩⟩
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, sub_zero, Submodule.Quotient.mk_eq_zero] at h
  have hev : ∀ w ∈ I, φ w 1 = 0 := fun w hw ↦ by
    refine Submodule.span_induction (p := fun u _ ↦ φ u (1 : MvPolynomial (Fin 1) ℚ) = 0)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
      (fun a u _ hu ↦ by
        change φ (a * u) 1 = 0; rw [map_mul]
        change φ a (φ u 1) = 0; rw [hu, map_zero]) hw
    rintro _ rfl; rw [toPolynomialEndAlgHom_D, MvPolynomial.weylPderiv_apply,
      MvPolynomial.pderiv_one]
  have h10 : (1 : MvPolynomial (Fin 1) ℚ) = 0 :=
    (by rw [show φ 1 = 1 from map_one _]; rfl : (1 : MvPolynomial (Fin 1) ℚ) = φ 1 1).trans
      (hev 1 h)
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congrArg MvPolynomial.constantCoeff h10)

-- Concrete witness that `WeylAlgebra ℚ (Fin 1) ⧸ (∂)` admits a length-2 strictly filtered free
-- resolution and has projective dimension at most 2.
private theorem witness_quotient_D_fin1_rat_pd_le_two :
    ∃ (Γ : ℕ → Submodule ℚ (WeylAlgebra ℚ (Fin 1) ⧸
        Ideal.span ({D ℚ (0 : Fin 1)} : Set (WeylAlgebra ℚ (Fin 1)))))
      (_ : IsModuleFiltration (bernsteinFiltration ℚ (Fin 1))
        (prev (bernsteinFiltration ℚ (Fin 1))) Γ (modulePrev Γ)),
      Nonempty (StrictBernsteinFreeResolution ℚ (Fin 1) Γ) ∧
      HasProjectiveDimensionLE (ModuleCat.of (WeylAlgebra ℚ (Fin 1))
        (WeylAlgebra ℚ (Fin 1) ⧸
          Ideal.span ({D ℚ (0 : Fin 1)} : Set (WeylAlgebra ℚ (Fin 1))))) 2 := by
  let Q := WeylAlgebra ℚ (Fin 1) ⧸ Ideal.span ({D ℚ (0 : Fin 1)} : Set (WeylAlgebra ℚ (Fin 1)))
  have hfin : Module.Finite (WeylAlgebra ℚ (Fin 1)) Q :=
    Module.Finite.of_surjective (Ideal.span ({D ℚ (0 : Fin 1)} : Set _)).mkQ
      (Submodule.Quotient.mk_surjective _)
  obtain ⟨s, hs⟩ := hfin.fg_top; let Γ := stdModuleFiltration (bernsteinFiltration ℚ (Fin 1)) s
  refine ⟨Γ, inferInstance, exists_strictBernsteinFreeResolution ℚ (Fin 1) Γ
    (isGoodModuleFiltration_stdModuleFiltration (bernsteinFiltration ℚ (Fin 1)) hs), ?_⟩
  simpa using hasProjectiveDimensionLE_two_mul_card (K := ℚ) (σ := Fin 1) (N := Q)
end ConcreteWitness
end PaperLib.WeylAlgebra
