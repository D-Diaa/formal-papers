module

public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStabilization
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.TracialRank
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Coordinate-Shift Calculus on Compact Stabilization $\mathcal{K} \otimes A$

Develops the isometric coordinate-shift calculus on `FinMat A` and `CompactStabilization A`
induced by embeddings `ℕ ↪ ℕ`, including even/odd embeddings `evenEmb` and `oddEmb`, the linear
isometries `shiftFinMat` and `shiftLMap`, the diagonal $*$-homomorphisms `shiftHom`, distribution
of Rørdam cut-downs across orthogonal direct sums, and Cuntz subequivalence/equivalence laws for
shifted orthogonal sums.

## Main declarations

- `CStarAlgebra.CompactStabilization.evenEmb`, `CStarAlgebra.CompactStabilization.oddEmb`,
  `CStarAlgebra.CompactStabilization.disjoint_range_evenEmb_oddEmb`: even and odd coordinate
  embeddings into $\mathbb{N}$.
- `CStarAlgebra.CompactStabilization.shiftFinMat`,
  `CStarAlgebra.CompactStabilization.shiftFinMat_mul`,
  `CStarAlgebra.CompactStabilization.star_shiftFinMat`,
  `CStarAlgebra.CompactStabilization.shiftFinMat_mul_eq_zero`: isometric matrix-unit shift maps
  on `FinMat A`.
- `CStarAlgebra.CompactStabilization.shiftLMap`,
  `CStarAlgebra.CompactStabilization.shiftLMap_mul`,
  `CStarAlgebra.CompactStabilization.star_shiftLMap`,
  `CStarAlgebra.CompactStabilization.shiftLMap_mul_eq_zero`: continuous extension to
  `CompactStabilization A`.
- `CStarAlgebra.CompactStabilization.shiftHom`,
  `CStarAlgebra.CompactStabilization.shiftHom_mul_eq_zero`,
  `CStarAlgebra.CompactStabilization.cutDown_shiftHom_add_shiftHom`,
  `CStarAlgebra.CompactStabilization.cuntzEquiv_shiftHom`,
  `CStarAlgebra.CompactStabilization.cuntzEquiv_shiftHom_shiftHom`,
  `CStarAlgebra.CompactStabilization.cuntzSubequiv_shiftHom_add_shiftHom`,
  `CStarAlgebra.CompactStabilization.cuntzEquiv_shiftHom_add_shiftHom`: diagonal shift
  $*$-homomorphisms and Cuntz comparison laws.
-/

public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder

namespace CStarAlgebra

/-- Scoped spectral partial order on `CompactStabilization A`. -/
scoped instance instCompactStabilizationPartialOrder {A : Type*} [NonUnitalCStarAlgebra A] :
    PartialOrder (CompactStabilization A) := CStarAlgebra.spectralOrder _

/-- Scoped `StarOrderedRing` instance for `CompactStabilization A`. -/
scoped instance instCompactStabilizationStarOrderedRing {A : Type*} [NonUnitalCStarAlgebra A] :
    StarOrderedRing (CompactStabilization A) := CStarAlgebra.spectralOrderedRing _

private lemma sqrt_mul_self_mul_sqrt {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {x : E} (hx : 0 ≤ x) : CFC.sqrt x * x * CFC.sqrt x = x * x := by
  have h := CFC.sqrt_mul_sqrt_self x hx
  calc CFC.sqrt x * x * CFC.sqrt x
      = CFC.sqrt x * (CFC.sqrt x * CFC.sqrt x) * CFC.sqrt x := by rw [h]
    _ = (CFC.sqrt x * CFC.sqrt x) * (CFC.sqrt x * CFC.sqrt x) := by simp only [mul_assoc]
    _ = x * x := by rw [h]

namespace CompactStabilization

/-- Even coordinate embedding `n ↦ 2 * n` into `ℕ`. -/
@[expose] def evenEmb : ℕ ↪ ℕ := ⟨fun n ↦ 2 * n, fun _ _ h ↦ by dsimp at h; omega⟩

/-- Odd coordinate embedding `n ↦ 2 * n + 1` into `ℕ`. -/
@[expose] def oddEmb : ℕ ↪ ℕ := ⟨fun n ↦ 2 * n + 1, fun _ _ h ↦ by dsimp at h; omega⟩

/-- Evaluation formula for `evenEmb`. -/
@[simp] lemma evenEmb_apply (n : ℕ) : evenEmb n = 2 * n := rfl

/-- Evaluation formula for `oddEmb`. -/
@[simp] lemma oddEmb_apply (n : ℕ) : oddEmb n = 2 * n + 1 := rfl

/-- The ranges of `evenEmb` and `oddEmb` are disjoint. -/
lemma disjoint_range_evenEmb_oddEmb : Disjoint (Set.range evenEmb) (Set.range oddEmb) := by
  rw [Set.disjoint_left]; rintro _ ⟨m, rfl⟩ ⟨n, h⟩
  simp only [evenEmb_apply, oddEmb_apply] at h; omega

section FinMatShift

variable {A : Type*} [NonUnitalCStarAlgebra A]

private def shiftFinMatLinear (f g : ℕ ↪ ℕ) : FinMat A →ₗ[ℂ] FinMat A where
  toFun X := ⟨Finsupp.embDomain (f.prodMap g) X.toFinsupp⟩
  map_add' _ _ := by ext i j; simp [Finsupp.embDomain_add]
  map_smul' c X := by
    ext i j; change (Finsupp.embDomain (f.prodMap g) (c • X.toFinsupp)) (i, j) =
      c • (Finsupp.embDomain (f.prodMap g) X.toFinsupp) (i, j)
    simp only [Finsupp.embDomain_apply]; split_ifs <;> simp

private lemma shiftFinMatLinear_single (f g : ℕ ↪ ℕ) (i j : ℕ) (a : A) :
    shiftFinMatLinear f g (FinMat.single i j a) = FinMat.single (f i) (g j) a := by
  ext r s; change (Finsupp.embDomain (f.prodMap g) (Finsupp.single (i, j) a)) (r, s) =
    Finsupp.single (f i, g j) a (r, s); rw [Finsupp.embDomain_single]; rfl

private lemma shiftFinMatLinear_sum_single (f g : ℕ ↪ ℕ) (X : FinMat A) :
    shiftFinMatLinear f g X =
      ∑ p ∈ X.toFinsupp.support, FinMat.single (f p.1) (g p.2) (X.toFinsupp p) := by
  conv_lhs => rw [FinMat.sum_single X]
  rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ shiftFinMatLinear_single f g p.1 p.2 _

private lemma star_shiftFinMatLinear (f g : ℕ ↪ ℕ) (X : FinMat A) :
    star (shiftFinMatLinear f g X) = shiftFinMatLinear g f (star X) := by
  rw [shiftFinMatLinear_sum_single f g X, shiftFinMatLinear_sum_single g f (star X), star_sum]
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
    (fun _ hp ↦ Finsupp.mem_support_iff.mpr
      (by rw [FinMat.star_toFinsupp_apply]; exact star_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)))
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(q.2, q.1), Finsupp.mem_support_iff.mpr fun h0 ↦
      (Finsupp.mem_support_iff.mp hq) (by rw [FinMat.star_toFinsupp_apply, h0, star_zero]), rfl⟩)
    (fun _ _ ↦ by rw [FinMat.star_single, FinMat.star_toFinsupp_apply])

private lemma shiftFinMatLinear_mul (h f g : ℕ ↪ ℕ) (X Y : FinMat A) :
    shiftFinMatLinear h f X * shiftFinMatLinear f g Y = shiftFinMatLinear h g (X * Y) := by
  conv_rhs => rw [FinMat.sum_single X, FinMat.sum_single Y]
  rw [Finset.sum_mul, map_sum]; simp_rw [Finset.mul_sum, map_sum, FinMat.single_mul_single]
  rw [shiftFinMatLinear_sum_single h f X, shiftFinMatLinear_sum_single f g Y, Finset.sum_mul]
  simp_rw [Finset.mul_sum, FinMat.single_mul_single]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hpq : p.2 = q.1 <;> simp [hpq, f.injective.eq_iff, shiftFinMatLinear_single]

private lemma shiftFinMatLinear_mul_eq_zero {f₁ g₁ f₂ g₂ : ℕ ↪ ℕ}
    (h : Disjoint (Set.range g₁) (Set.range f₂)) (X Y : FinMat A) :
    shiftFinMatLinear f₁ g₁ X * shiftFinMatLinear f₂ g₂ Y = 0 := by
  rw [shiftFinMatLinear_sum_single f₁ g₁ X, shiftFinMatLinear_sum_single f₂ g₂ Y, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun q _ ↦ by
    rw [FinMat.single_mul_single, ite_eq_right_iff.mpr
      fun heq ↦ (Set.disjoint_left.mp h ⟨p.2, rfl⟩ ⟨q.1, heq.symm⟩).elim]

private lemma norm_shiftFinMatLinear_diag (f : ℕ ↪ ℕ) (X : FinMat A) :
    ‖shiftFinMatLinear f f X‖ = ‖X‖ := by
  let n := X.bound
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let sHom : FinMat A →⋆ₙₐ[ℂ] FinMat A :=
    { toFun := shiftFinMatLinear f f, map_zero' := (shiftFinMatLinear f f).map_zero,
      map_add' := map_add _, map_smul' := map_smul _,
      map_mul' := fun X Y ↦ (shiftFinMatLinear_mul f f f X Y).symm,
      map_star' := fun X ↦ (star_shiftFinMatLinear f f X).symm }
  let φ : CStarMatrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ] CompactStabilization A :=
    (ofFinMat A).comp (sHom.comp (FinMat.ofMatrixHom n A))
  have hφ_inj : Function.Injective φ := fun M₁ M₂ hM ↦ by
    ext i j; have hij := congrArg (fun Z : FinMat A ↦ Z.toFinsupp (f i.1, f j.1))
      (ofFinMat_injective A hM)
    change (Finsupp.embDomain (f.prodMap f) (FinMat.ofMatrix n M₁).toFinsupp) (f i.1, f j.1) =
      (Finsupp.embDomain (f.prodMap f) (FinMat.ofMatrix n M₂).toFinsupp) (f i.1, f j.1) at hij
    rw [show (f i.1, f j.1) = (f.prodMap f) (i.1, j.1) from rfl,
      Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self] at hij
    simpa [FinMat.ofMatrix_apply, i.2, j.2] using hij
  have hnorm := NonUnitalStarAlgHom.norm_map φ hφ_inj (X.toMatrix n)
  rw [show φ (X.toMatrix n) = ofFinMat A (shiftFinMatLinear f f X) by
      change ofFinMat A (shiftFinMatLinear f f (FinMat.ofMatrix n (X.toMatrix n))) = _
      rw [FinMat.ofMatrix_toMatrix le_rfl], norm_ofFinMat] at hnorm
  calc ‖shiftFinMatLinear f f X‖ = ‖X.toMatrix n‖ := hnorm
    _ = ‖cornerMat A n (X.toMatrix n)‖ := by
        simpa [dist_zero_right] using ((cornerMat_isometry A n).dist_eq (X.toMatrix n) 0).symm
    _ = ‖X‖ := by
        change ‖ofFinMat A (FinMat.ofMatrix n (X.toMatrix n))‖ = ‖X‖
        rw [FinMat.ofMatrix_toMatrix le_rfl, norm_ofFinMat]

private lemma norm_shiftFinMatLinear (f g : ℕ ↪ ℕ) (X : FinMat A) :
    ‖shiftFinMatLinear f g X‖ = ‖X‖ := by
  have hsq : ‖shiftFinMatLinear f g X‖ * ‖shiftFinMatLinear f g X‖ = ‖X‖ * ‖X‖ := by
    rw [← CStarRing.norm_star_mul_self, star_shiftFinMatLinear, shiftFinMatLinear_mul,
      norm_shiftFinMatLinear_diag, CStarRing.norm_star_mul_self]
  nlinarith [norm_nonneg (shiftFinMatLinear f g X), norm_nonneg X]

/-- Isometric linear entry-shift `(i, j) ↦ (f i, g j)` on `FinMat A`. -/
def shiftFinMat (f g : ℕ ↪ ℕ) : FinMat A →ₗᵢ[ℂ] FinMat A where
  toLinearMap := shiftFinMatLinear f g; norm_map' := norm_shiftFinMatLinear f g

/-- Underlying `Finsupp.embDomain` representation of `shiftFinMat f g X`. -/
lemma shiftFinMat_def (f g : ℕ ↪ ℕ) (X : FinMat A) :
    (shiftFinMat f g X).toFinsupp = Finsupp.embDomain (f.prodMap g) X.toFinsupp := by rfl

/-- Action of `shiftFinMat f g` on a single matrix unit `FinMat.single i j a`. -/
@[simp] lemma shiftFinMat_single (f g : ℕ ↪ ℕ) (i j : ℕ) (a : A) :
    shiftFinMat f g (FinMat.single i j a) = FinMat.single (f i) (g j) a :=
  shiftFinMatLinear_single f g i j a

/-- Composition law for `shiftFinMat`. -/
lemma shiftFinMat_comp (f₁ g₁ f₂ g₂ : ℕ ↪ ℕ) (X : FinMat A) :
    shiftFinMat f₁ g₁ (shiftFinMat f₂ g₂ X) = shiftFinMat (f₂.trans f₁) (g₂.trans g₁) X := by
  ext i j; simp only [shiftFinMat_def]
  rw [show (f₂.trans f₁).prodMap (g₂.trans g₁) = (f₂.prodMap g₂).trans (f₁.prodMap g₁) by
    ext ⟨_, _⟩ <;> rfl, Finsupp.embDomain_trans_apply]

/-- Identity shift on `FinMat A`. -/
@[simp] lemma shiftFinMat_refl (X : FinMat A) :
    shiftFinMat (Function.Embedding.refl ℕ) (Function.Embedding.refl ℕ) X = X := by
  ext i j; simp only [shiftFinMat_def]
  rw [show (Function.Embedding.refl ℕ).prodMap (Function.Embedding.refl ℕ) =
    Function.Embedding.refl (ℕ × ℕ) by ext ⟨_, _⟩ <;> rfl, Finsupp.embDomain_refl]; rfl

/-- Adjoint law `(shiftFinMat f g X)^* = shiftFinMat g f (star X)`. -/
lemma star_shiftFinMat (f g : ℕ ↪ ℕ) (X : FinMat A) :
    star (shiftFinMat f g X) = shiftFinMat g f (star X) := star_shiftFinMatLinear f g X

/-- Multiplication compatibility for `shiftFinMat`. -/
lemma shiftFinMat_mul (h f g : ℕ ↪ ℕ) (X Y : FinMat A) :
    shiftFinMat h f X * shiftFinMat f g Y = shiftFinMat h g (X * Y) :=
  shiftFinMatLinear_mul h f g X Y

/-- Orthogonality of `shiftFinMat` when inner ranges are disjoint. -/
lemma shiftFinMat_mul_eq_zero {f₁ g₁ f₂ g₂ : ℕ ↪ ℕ}
    (h : Disjoint (Set.range g₁) (Set.range f₂)) (X Y : FinMat A) :
    shiftFinMat f₁ g₁ X * shiftFinMat f₂ g₂ Y = 0 := shiftFinMatLinear_mul_eq_zero h X Y

end FinMatShift

section StabilizationShift

variable {A : Type*} [NonUnitalCStarAlgebra A]

private lemma completion_eq {γ : Type*} [TopologicalSpace γ] [T2Space γ]
    (f g : CompactStabilization A → γ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ X : FinMat A, f (ofFinMat A X) = g (ofFinMat A X)) (x : CompactStabilization A) :
    f x = g x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq hf hg | ih X => exact h X

private lemma completion_eq₂ {γ : Type*} [TopologicalSpace γ] [T2Space γ]
    (f g : CompactStabilization A → CompactStabilization A → γ)
    (hf : Continuous fun p : CompactStabilization A × CompactStabilization A ↦ f p.1 p.2)
    (hg : Continuous fun p : CompactStabilization A × CompactStabilization A ↦ g p.1 p.2)
    (h : ∀ X Y : FinMat A, f (ofFinMat A X) (ofFinMat A Y) = g (ofFinMat A X) (ofFinMat A Y))
    (x y : CompactStabilization A) : f x y = g x y := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq hf hg | ih X Y => exact h X Y

private def ofFinMatLinearIsometry :
    FinMat A →ₗᵢ[ℂ] CompactStabilization A where
  toFun := ofFinMat A; map_add' := map_add _; map_smul' := map_smul _; norm_map' := norm_ofFinMat

/-- Isometric linear entry-shift `(i, j) ↦ (f i, g j)` on `CompactStabilization A`. -/
def shiftLMap (f g : ℕ ↪ ℕ) : CompactStabilization A →ₗᵢ[ℂ] CompactStabilization A :=
  let L := ofFinMatLinearIsometry.comp (shiftFinMat f g)
  have huc : UniformContinuous L := L.isometry.uniformContinuous
  let ext := UniformSpace.Completion.extension L
  have hext : Continuous ext := UniformSpace.Completion.continuous_extension
  { toFun := ext
    map_add' := completion_eq₂ (fun x y ↦ ext (x + y)) (fun x y ↦ ext x + ext y)
      (hext.comp continuous_add) ((hext.comp continuous_fst).add (hext.comp continuous_snd))
      fun X Y ↦ by
        rw [← map_add (ofFinMat A)]
        exact (UniformSpace.Completion.extension_coe huc (X + Y)).trans (by
          rw [map_add, ← UniformSpace.Completion.extension_coe huc X,
            ← UniformSpace.Completion.extension_coe huc Y]; rfl)
    map_smul' c := completion_eq (fun x ↦ ext (c • x)) (fun x ↦ c • ext x)
      (hext.comp (continuous_const_smul c)) ((continuous_const_smul c).comp hext) fun X ↦ by
        rw [← map_smul (ofFinMat A)]
        exact (UniformSpace.Completion.extension_coe huc (c • X)).trans
          (by rw [map_smul, ← UniformSpace.Completion.extension_coe huc X]; rfl)
    norm_map' := completion_eq (fun x ↦ ‖ext x‖) (fun x ↦ ‖x‖)
      (continuous_norm.comp hext) continuous_norm fun X ↦ by
        calc ‖ext (ofFinMat A X)‖ = ‖L X‖ :=
              congrArg norm (UniformSpace.Completion.extension_coe huc X)
          _ = ‖X‖ := L.norm_map X
          _ = ‖ofFinMat A X‖ := (norm_ofFinMat X).symm }

/-- Action of `shiftLMap f g` on the dense subalgebra `FinMat A`. -/
@[simp] lemma shiftLMap_ofFinMat (f g : ℕ ↪ ℕ) (X : FinMat A) :
    shiftLMap f g (ofFinMat A X) = ofFinMat A (shiftFinMat f g X) :=
  UniformSpace.Completion.extension_coe
    (ofFinMatLinearIsometry.comp (shiftFinMat f g)).isometry.uniformContinuous X

/-- Action of `shiftLMap f g` on a single matrix unit `single A i j a`. -/
@[simp] lemma shiftLMap_single (f g : ℕ ↪ ℕ) (i j : ℕ) (a : A) :
    shiftLMap f g (single A i j a) = single A (f i) (g j) a := by
  change shiftLMap f g (ofFinMat A (FinMat.single i j a)) =
    ofFinMat A (FinMat.single (f i) (g j) a); rw [shiftLMap_ofFinMat, shiftFinMat_single]

/-- Composition law for `shiftLMap`. -/
lemma shiftLMap_comp (f₁ g₁ f₂ g₂ : ℕ ↪ ℕ) (x : CompactStabilization A) :
    shiftLMap f₁ g₁ (shiftLMap f₂ g₂ x) = shiftLMap (f₂.trans f₁) (g₂.trans g₁) x :=
  completion_eq _ _ ((shiftLMap f₁ g₁).continuous.comp (shiftLMap f₂ g₂).continuous)
    (shiftLMap (f₂.trans f₁) (g₂.trans g₁)).continuous
    (fun X ↦ by
      dsimp only [Function.comp_apply]
      rw [shiftLMap_ofFinMat, shiftLMap_ofFinMat, shiftFinMat_comp, shiftLMap_ofFinMat]) x

/-- Identity shift on `CompactStabilization A`. -/
@[simp] lemma shiftLMap_refl (x : CompactStabilization A) :
    shiftLMap (Function.Embedding.refl ℕ) (Function.Embedding.refl ℕ) x = x :=
  completion_eq _ _ (shiftLMap _ _).continuous continuous_id
    (fun X ↦ (shiftLMap_ofFinMat _ _ X).trans (congrArg (ofFinMat A) (shiftFinMat_refl X))) x

/-- Adjoint law `(shiftLMap f g x)^* = shiftLMap g f (star x)`. -/
lemma star_shiftLMap (f g : ℕ ↪ ℕ) (x : CompactStabilization A) :
    star (shiftLMap f g x) = shiftLMap g f (star x) :=
  completion_eq _ _ (continuous_star.comp (shiftLMap f g).continuous)
    ((shiftLMap g f).continuous.comp continuous_star)
    (fun X ↦ by
      dsimp only [Function.comp_apply]
      rw [shiftLMap_ofFinMat, ← map_star (ofFinMat A), star_shiftFinMat, ← shiftLMap_ofFinMat,
        map_star (ofFinMat A)]) x

/-- Multiplication compatibility for `shiftLMap`. -/
lemma shiftLMap_mul (h f g : ℕ ↪ ℕ) (x y : CompactStabilization A) :
    shiftLMap h f x * shiftLMap f g y = shiftLMap h g (x * y) :=
  completion_eq₂ (fun u v ↦ shiftLMap h f u * shiftLMap f g v) (fun u v ↦ shiftLMap h g (u * v))
    (((shiftLMap h f).continuous.comp continuous_fst).mul
      ((shiftLMap f g).continuous.comp continuous_snd))
    ((shiftLMap h g).continuous.comp continuous_mul)
    (fun X Y ↦ by
      rw [shiftLMap_ofFinMat, shiftLMap_ofFinMat, ← map_mul (ofFinMat A), shiftFinMat_mul,
        ← shiftLMap_ofFinMat, map_mul (ofFinMat A)]) x y

/-- Orthogonality of `shiftLMap` when inner ranges are disjoint. -/
lemma shiftLMap_mul_eq_zero {f₁ g₁ f₂ g₂ : ℕ ↪ ℕ}
    (h : Disjoint (Set.range g₁) (Set.range f₂)) (x y : CompactStabilization A) :
    shiftLMap f₁ g₁ x * shiftLMap f₂ g₂ y = 0 :=
  completion_eq₂ (fun u v ↦ shiftLMap f₁ g₁ u * shiftLMap f₂ g₂ v) (fun _ _ ↦ 0)
    (((shiftLMap f₁ g₁).continuous.comp continuous_fst).mul
      ((shiftLMap f₂ g₂).continuous.comp continuous_snd)) continuous_const
    (fun X Y ↦ by
      rw [shiftLMap_ofFinMat, shiftLMap_ofFinMat, ← map_mul (ofFinMat A),
        shiftFinMat_mul_eq_zero h, map_zero]) x y

/-- Diagonal coordinate-shift $*$-homomorphism `Σ_f = shiftLMap f f` on
`CompactStabilization A`. -/
def shiftHom (f : ℕ ↪ ℕ) : CompactStabilization A →⋆ₙₐ[ℂ] CompactStabilization A where
  toFun := shiftLMap f f; map_zero' := map_zero _; map_add' := map_add _
  map_smul' := map_smul _; map_mul' x y := (shiftLMap_mul f f f x y).symm
  map_star' x := (star_shiftLMap f f x).symm

/-- Underlying evaluation formula for `shiftHom f`. -/
lemma shiftHom_apply (f : ℕ ↪ ℕ) (x : CompactStabilization A) :
    shiftHom f x = shiftLMap f f x := by rfl

/-- `shiftHom f` is an isometry. -/
lemma shiftHom_isometry (f : ℕ ↪ ℕ) : Isometry (shiftHom (A := A) f) :=
  (shiftLMap (A := A) f f).isometry

/-- `shiftHom f` preserves norms. -/
@[simp] lemma norm_shiftHom (f : ℕ ↪ ℕ) (x : CompactStabilization A) : ‖shiftHom f x‖ = ‖x‖ :=
  (shiftLMap (A := A) f f).norm_map x

/-- `shiftHom f` is injective. -/
lemma shiftHom_injective (f : ℕ ↪ ℕ) : Function.Injective (shiftHom (A := A) f) :=
  (shiftHom_isometry f).injective

/-- Action of `shiftHom f` on a matrix unit `single A i j a`. -/
@[simp] lemma shiftHom_single (f : ℕ ↪ ℕ) (i j : ℕ) (a : A) :
    shiftHom f (single A i j a) = single A (f i) (f j) a := shiftLMap_single f f i j a

/-- Composition law for `shiftHom`. -/
lemma shiftHom_comp (f g : ℕ ↪ ℕ) (x : CompactStabilization A) :
    shiftHom f (shiftHom g x) = shiftHom (g.trans f) x := shiftLMap_comp f f g g x

/-- Identity shift on `CompactStabilization A`. -/
@[simp] lemma shiftHom_refl (x : CompactStabilization A) :
    shiftHom (Function.Embedding.refl ℕ) x = x := shiftLMap_refl x

/-- Orthogonality of `shiftHom f` and `shiftHom g` for disjoint embeddings. -/
lemma shiftHom_mul_eq_zero {f g : ℕ ↪ ℕ} (h : Disjoint (Set.range f) (Set.range g))
    (x y : CompactStabilization A) :
    shiftHom f x * shiftHom g y = 0 := shiftLMap_mul_eq_zero h x y

/-- `shiftHom f` preserves positivity in the spectral order. -/
lemma shiftHom_nonneg (f : ℕ ↪ ℕ) {a : CompactStabilization A} (ha : 0 ≤ a) : 0 ≤ shiftHom f a :=
  map_nonneg (shiftHom f) ha

/-- Naturality of `shiftLMap` with respect to `CompactStabilization.map φ`. -/
lemma map_shiftLMap {B : Type*} [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B)
    (f g : ℕ ↪ ℕ) (x : CompactStabilization A) :
    map φ (shiftLMap f g x) = shiftLMap f g (map φ x) :=
  completion_eq _ _ ((map_continuous (map φ)).comp (shiftLMap f g).continuous)
    ((shiftLMap f g).continuous.comp (map_continuous (map φ))) (fun X ↦ by
      dsimp only [Function.comp_apply]
      have hX : ofFinMat A X = ∑ p ∈ X.toFinsupp.support, single A p.1 p.2 (X.toFinsupp p) := by
        conv_lhs => rw [FinMat.sum_single X]
        simp only [map_sum]; rfl
      rw [hX, map_sum, map_sum, map_sum, map_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
        rw [shiftLMap_single, map_single, map_single, shiftLMap_single]) x

/-- Naturality of `shiftHom` with respect to `CompactStabilization.map φ`. -/
lemma map_comp_shiftHom {B : Type*} [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (f : ℕ ↪ ℕ) :
    (map φ).comp (shiftHom f) = (shiftHom f).comp (map φ) :=
  NonUnitalStarAlgHom.ext fun x ↦ map_shiftLMap φ f f x

/-- Cut-downs distribute across orthogonal direct sums along disjoint embeddings. -/
lemma cutDown_shiftHom_add_shiftHom {f g : ℕ ↪ ℕ} (h : Disjoint (Set.range f) (Set.range g))
    {a b : CompactStabilization A} (ha : 0 ≤ a) (hb : 0 ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    cutDown ε (shiftHom f a + shiftHom g b) =
      shiftHom f (cutDown ε a) + shiftHom g (cutDown ε b) := by
  have ha' := (shiftHom_nonneg f ha).isSelfAdjoint
  have hb' := (shiftHom_nonneg g hb).isSelfAdjoint
  rw [cutDown_def, cfcₙ_add_of_mul_eq_zero ha' hb' (shiftHom_mul_eq_zero h a b)
    (continuous_cutFun ε) (cutFun_zero_of_nonneg hε),
    ← (shiftHom f).map_cfcₙ (cutFun ε) a (continuous_cutFun ε).continuousOn
      (cutFun_zero_of_nonneg hε) (map_continuous _) ha.isSelfAdjoint ha',
    ← (shiftHom g).map_cfcₙ (cutFun ε) b (continuous_cutFun ε).continuousOn
      (cutFun_zero_of_nonneg hε) (map_continuous _) hb.isSelfAdjoint hb',
    cutDown_def, cutDown_def]

private lemma cuntzSubequiv_shiftHom_shiftHom (u v : ℕ ↪ ℕ) {a : CompactStabilization A}
    (ha : 0 ≤ a) : CuntzSubequiv (shiftHom u a) (shiftHom v a) := by
  have hconj : star (shiftLMap v u (CFC.sqrt a)) * shiftHom v a * shiftLMap v u (CFC.sqrt a) =
      shiftHom u (a * a) := by
    rw [star_shiftLMap, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, shiftHom_apply,
      shiftLMap_mul, shiftLMap_mul, sqrt_mul_self_mul_sqrt ha, shiftHom_apply]
  exact ((cuntzEquiv_mul_self ha).map (shiftHom u)).subequiv_left.trans
    (hconj ▸ cuntzSubequiv_star_mul_mul (shiftHom v a) _)

/-- Every shifted element `shiftHom f a` is Cuntz equivalent to `shiftHom g a`. -/
theorem cuntzEquiv_shiftHom_shiftHom (u v : ℕ ↪ ℕ) {a : CompactStabilization A} (ha : 0 ≤ a) :
    CuntzEquiv (shiftHom u a) (shiftHom v a) :=
  ⟨cuntzSubequiv_shiftHom_shiftHom u v ha, cuntzSubequiv_shiftHom_shiftHom v u ha⟩

/-- Every shifted element `shiftHom f a` is Cuntz equivalent to `a`. -/
theorem cuntzEquiv_shiftHom (f : ℕ ↪ ℕ) {a : CompactStabilization A} (ha : 0 ≤ a) :
    CuntzEquiv (shiftHom f a) a := by
  simpa using cuntzEquiv_shiftHom_shiftHom f (Function.Embedding.refl ℕ) ha

/-- Orthogonal direct sum preserves Cuntz subequivalence in each summand. -/
theorem cuntzSubequiv_shiftHom_add_shiftHom {f g : ℕ ↪ ℕ}
    (hfg : Disjoint (Set.range f) (Set.range g)) {a₁ a₂ b₁ b₂ : CompactStabilization A}
    (ha : CuntzSubequiv a₁ a₂) (hb : CuntzSubequiv b₁ b₂) :
    CuntzSubequiv (shiftHom f a₁ + shiftHom g b₁) (shiftHom f a₂ + shiftHom g b₂) := by
  intro ε hε; obtain ⟨d₁, hd₁⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨d₂, hd₂⟩ := hb (ε / 2) (half_pos hε); refine ⟨shiftHom f d₁ + shiftHom g d₂, ?_⟩
  rw [show star (shiftHom f d₁ + shiftHom g d₂) * (shiftHom f a₂ + shiftHom g b₂) *
      (shiftHom f d₁ + shiftHom g d₂) - (shiftHom f a₁ + shiftHom g b₁) =
      shiftHom f (star d₁ * a₂ * d₁ - a₁) + shiftHom g (star d₂ * b₂ * d₂ - b₁) by
    simp only [star_add, add_mul, mul_add, ← map_star, ← map_mul,
      shiftHom_mul_eq_zero hfg, shiftHom_mul_eq_zero hfg.symm, add_zero, zero_add, map_sub]; abel]
  exact (norm_add_le _ _).trans_lt (by rw [norm_shiftHom, norm_shiftHom]; linarith)

private lemma cuntzSubequiv_shiftHom_add_shiftHom_pair {f₁ f₂ g₁ g₂ : ℕ ↪ ℕ}
    (hf : Disjoint (Set.range f₁) (Set.range f₂)) (hg : Disjoint (Set.range g₁) (Set.range g₂))
    {a b : CompactStabilization A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CuntzSubequiv (shiftHom f₁ a + shiftHom f₂ b) (shiftHom g₁ a + shiftHom g₂ b) := by
  let d := shiftLMap g₁ f₁ (CFC.sqrt a) + shiftLMap g₂ f₂ (CFC.sqrt b)
  have hd_eq : star d * (shiftHom g₁ a + shiftHom g₂ b) * d =
      shiftHom f₁ (a * a) + shiftHom f₂ (b * b) := by
    simp only [d, star_add, star_shiftLMap, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, shiftHom_apply, add_mul, mul_add,
      shiftLMap_mul_eq_zero hg, shiftLMap_mul_eq_zero hg.symm, shiftLMap_mul, add_zero, zero_add,
      sqrt_mul_self_mul_sqrt ha, sqrt_mul_self_mul_sqrt hb]
  exact (cuntzSubequiv_shiftHom_add_shiftHom hf (cuntzEquiv_mul_self ha).subequiv_left
    (cuntzEquiv_mul_self hb).subequiv_left).trans (hd_eq ▸ cuntzSubequiv_star_mul_mul _ d)

/-- Reindexing invariance of orthogonal direct sums along any two pairs of disjoint embeddings. -/
theorem cuntzEquiv_shiftHom_add_shiftHom {f₁ f₂ g₁ g₂ : ℕ ↪ ℕ}
    (hf : Disjoint (Set.range f₁) (Set.range f₂)) (hg : Disjoint (Set.range g₁) (Set.range g₂))
    {a b : CompactStabilization A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CuntzEquiv (shiftHom f₁ a + shiftHom f₂ b) (shiftHom g₁ a + shiftHom g₂ b) :=
  ⟨cuntzSubequiv_shiftHom_add_shiftHom_pair hf hg ha hb,
   cuntzSubequiv_shiftHom_add_shiftHom_pair hg hf ha hb⟩

end StabilizationShift

end CompactStabilization

end CStarAlgebra
