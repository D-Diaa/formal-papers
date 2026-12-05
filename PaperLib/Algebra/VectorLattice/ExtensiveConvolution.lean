module

public import PaperLib.Algebra.VectorLattice.ExtensiveQuantity
public import PaperLib.Algebra.VectorLattice.SchwartzDuality
public import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Fubini Partial-Integral Symmetry and the Extensive Convolution Algebra

Building on `PaperLib.Algebra.VectorLattice.ExtensiveQuantity` and
`PaperLib.Algebra.VectorLattice.SchwartzDuality`, this module
(`PaperLib.Algebra.VectorLattice.ExtensiveConvolution`) establishes:

1. **Tensor-product Fubini symmetry and coalgebra convolution**: left and right partial integrals
   `PaperLib.LinearMap.leftPartialIntegral` and `PaperLib.LinearMap.rightPartialIntegral`, their
   Fubini identity against `TensorProduct.dualDistrib`, and the identification of the coalgebra
   convolution product on `Module.Dual R C` (`WithConv`) with both iterated partial integrals along
   `Coalgebra.comul`.
2. **Slice-admissible positive product calculus and finite-support Fubini**: slice-admissibility
   `PaperLib.Submodule.IsSliceAdmissible`, iterated product functionals
   `PaperLib.Submodule.sliceProduct` and `PaperLib.LinearMap.piSliceProduct` preserving monotonicity
   and nonnegativity, and finite-support Fubini symmetry for `PaperLib.Finsupp.toExtensive` and
   `PaperLib.Submodule.finsuppExtensive`.
3. **Lawvere–Schwartz convolution algebra on arbitrary monoids**: two-sided translation invariance
   `PaperLib.Submodule.IsBiTranslationInvariant`, convolution-admissibility
   `PaperLib.Submodule.IsConvAdmissible`, the unital associative `R`-algebra
   `PaperLib.Submodule.convExtensive` with unit `δ_1^A`, multiplicativity of total mass,
   preservation of monotonicity and nonnegativity, the Dirac monoid homomorphism
   `PaperLib.Submodule.convDiracMonoidHom`, the canonical algebra homomorphism
   `PaperLib.Submodule.monoidAlgebraToConvExtensive` (injective on `⊤` for every monoid `G`), and
   the explicit finite-monoid isomorphism `PaperLib.MonoidAlgebra.toConvExtensiveAlgEquiv` without
   `DecidableEq G`.

## Main definitions

- `PaperLib.LinearMap.leftPartialIntegral`, `PaperLib.LinearMap.rightPartialIntegral`:
  left and right tensor-product partial integrals.
- `PaperLib.LinearMap.piSliceProduct`, `PaperLib.Submodule.IsSliceAdmissible`,
  `PaperLib.Submodule.sliceProduct`: slice-admissible functionals and iterated slice products.
- `PaperLib.Submodule.IsBiTranslationInvariant`, `PaperLib.Submodule.rightTranslate`,
  `PaperLib.Submodule.IsConvAdmissible`, `PaperLib.Submodule.convExtensive`,
  `PaperLib.Submodule.convShift`: two-sided translation invariance and the extensive convolution
  algebra.
- `PaperLib.Submodule.convDirac`, `PaperLib.Submodule.convDiracMonoidHom`,
  `PaperLib.Submodule.monoidAlgebraToConvExtensive`,
  `PaperLib.MonoidAlgebra.toConvExtensiveAlgEquiv`: Dirac functionals and the monoid-algebra
  comparison homomorphism and finite-monoid isomorphism.

## Main results

- `PaperLib.LinearMap.dual_leftPartialIntegral_eq_dualDistrib`,
  `PaperLib.LinearMap.dualDistrib_eq_dual_rightPartialIntegral`,
  `PaperLib.LinearMap.dual_leftPartialIntegral_eq_dual_rightPartialIntegral`,
  `PaperLib.LinearMap.convMul_apply_eq_leftPartialIntegral`,
  `PaperLib.LinearMap.convMul_apply_eq_rightPartialIntegral`:
  tensor-product Fubini symmetry and coalgebra convolution bridge.
- `PaperLib.LinearMap.piSliceProduct_toExtensive_comm`,
  `PaperLib.Submodule.sliceProduct_mono`, `PaperLib.Submodule.sliceProduct_nonneg`,
  `PaperLib.Submodule.sliceProduct_finsuppExtensive_comm`,
  `PaperLib.Submodule.exists_nontrivial_isSliceAdmissible_and_not`:
  slice-product monotonicity, finite-support Fubini symmetry, and witnesses.
- `PaperLib.Submodule.coe_convExtensive_mul_apply_one`,
  `PaperLib.Submodule.convExtensive_mul_mono`, `PaperLib.Submodule.convExtensive_mul_nonneg`,
  `PaperLib.Submodule.monoidAlgebraToConvExtensive_top_injective`,
  `PaperLib.Submodule.exists_nontrivial_isConvAdmissible_and_not`:
  multiplicativity of total mass, positivity preservation, injectivity on `⊤`, and witnesses.

## References

- F. William Lawvere, *Categories of Space and of Quantity*, in *The Space of Mathematics*,
  De Gruyter, 1992, pp. 14–30, DOI: 10.1515/9783110870299.14.
- Laurent Schwartz, *Théorie des distributions à valeurs vectorielles. I*,
  Annales de l'Institut Fourier 7 (1957), 1–141, DOI: 10.5802/aif.68.
- Laurent Schwartz, *Théorie des distributions à valeurs vectorielles. II*,
  Annales de l'Institut Fourier 8 (1958), 1–209, DOI: 10.5802/aif.77.
- Susan Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series
  in Mathematics, vol. 82, American Mathematical Society, 1993, DOI: 10.1090/cbms/082,
  ISBN: 978-0-8218-0738-5.
- Charalambos D. Aliprantis and Owen Burkinshaw, *Positive Operators*,
  Springer Netherlands, 2006, DOI: 10.1007/978-1-4020-5008-4, ISBN: 9781402050077.
- John B. Conway, *A Course in Functional Analysis*, 2nd ed., Graduate Texts in Mathematics,
  vol. 96, Springer-Verlag, New York, 1990, ISBN: 0-387-97245-5.
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### Tensor-Product Fubini Symmetry, Coalgebra Convolution, and Slice Products -/

namespace LinearMap

section FubiniTensor
/-- Left partial integral `A ⊗[R] B →ₗ[R] B` (`a ⊗ₜ b ↦ μ a • b`), equal to
`PaperLib.LinearMap.vectorIntegral R A B`. -/
@[expose] def leftPartialIntegral (R A B : Type*) [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] :
    Module.Dual R A →ₗ[R] (A ⊗[R] B →ₗ[R] B) := vectorIntegral R A B

/-- Right partial integral `A ⊗[R] B →ₗ[R] A` sending `a ⊗ₜ b` to `ν b • a`. -/
@[expose] def rightPartialIntegral (R A B : Type*) [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] :
    Module.Dual R B →ₗ[R] (A ⊗[R] B →ₗ[R] A) :=
  (_root_.LinearMap.lcomp R A (TensorProduct.comm R A B).toLinearMap).comp (vectorIntegral R B A)

variable {R A B : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

/-- Definitional unfolding of `PaperLib.LinearMap.leftPartialIntegral` as
`PaperLib.LinearMap.vectorIntegral`. -/
lemma leftPartialIntegral_def : leftPartialIntegral R A B = vectorIntegral R A B := rfl

/-- Evaluating `PaperLib.LinearMap.leftPartialIntegral` on `a ⊗ₜ b` yields `μ a • b`. -/
@[simp, grind =] lemma leftPartialIntegral_tmul (μ : Module.Dual R A) (a : A) (b : B) :
    leftPartialIntegral R A B μ (a ⊗ₜ[R] b) = μ a • b := rfl

/-- Definitional unfolding of `PaperLib.LinearMap.rightPartialIntegral` via
`TensorProduct.comm`. -/
lemma rightPartialIntegral_def (ν : Module.Dual R B) :
    rightPartialIntegral R A B ν =
      (vectorIntegral R B A ν).comp (TensorProduct.comm R A B).toLinearMap := rfl

/-- Evaluating `PaperLib.LinearMap.rightPartialIntegral` on `a ⊗ₜ b` yields `ν b • a`. -/
@[simp, grind =] lemma rightPartialIntegral_tmul (ν : Module.Dual R B) (a : A) (b : B) :
    rightPartialIntegral R A B ν (a ⊗ₜ[R] b) = ν b • a := rfl

/-- Left Fubini identity: `ν (Π_L(μ)(z)) = (μ ⊗* ν)(z)` for every `z : A ⊗[R] B`. -/
theorem dual_leftPartialIntegral_eq_dualDistrib (μ : Module.Dual R A) (ν : Module.Dual R B)
    (z : A ⊗[R] B) :
    ν (leftPartialIntegral R A B μ z) = TensorProduct.dualDistrib R A B (μ ⊗ₜ[R] ν) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

/-- Right Fubini identity: `(μ ⊗* ν)(z) = μ (Π_R(ν)(z))` for every `z : A ⊗[R] B`. -/
theorem dualDistrib_eq_dual_rightPartialIntegral (μ : Module.Dual R A) (ν : Module.Dual R B)
    (z : A ⊗[R] B) :
    TensorProduct.dualDistrib R A B (μ ⊗ₜ[R] ν) z = μ (rightPartialIntegral R A B ν z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [mul_comm]
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

/-- Symmetric tensor-product Fubini identity `ν (Π_L(μ)(z)) = μ (Π_R(ν)(z))`. -/
theorem dual_leftPartialIntegral_eq_dual_rightPartialIntegral (μ : Module.Dual R A)
    (ν : Module.Dual R B) (z : A ⊗[R] B) :
    ν (leftPartialIntegral R A B μ z) = μ (rightPartialIntegral R A B ν z) :=
  (dual_leftPartialIntegral_eq_dualDistrib μ ν z).trans
    (dualDistrib_eq_dual_rightPartialIntegral μ ν z)
end FubiniTensor

section CoalgebraBridge
variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

/-- **Coalgebra convolution bridge (left partial integral)**: on any `R`-coalgebra `C`, the
coalgebra convolution product `(μ * ν) c` equals `ν (Π_L(μ)(Δ(c)))`. -/
theorem convMul_apply_eq_leftPartialIntegral (μ ν : Module.Dual R C) (c : C) :
    (WithConv.toConv μ * WithConv.toConv ν).ofConv c =
      ν (leftPartialIntegral R C C μ (Coalgebra.comul (R := R) c)) := by
  change (WithConv.toConv μ * WithConv.toConv ν) c = _
  rw [_root_.LinearMap.convMul_apply]; generalize Coalgebra.comul (R := R) c = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

/-- **Coalgebra convolution bridge (right partial integral)**: on any `R`-coalgebra `C`, the
coalgebra convolution product `(μ * ν) c` equals `μ (Π_R(ν)(Δ(c)))`. -/
theorem convMul_apply_eq_rightPartialIntegral (μ ν : Module.Dual R C) (c : C) :
    (WithConv.toConv μ * WithConv.toConv ν).ofConv c =
      μ (rightPartialIntegral R C C ν (Coalgebra.comul (R := R) c)) :=
  (convMul_apply_eq_leftPartialIntegral μ ν c).trans
    (dual_leftPartialIntegral_eq_dual_rightPartialIntegral μ ν _)
end CoalgebraBridge

section PiSliceProduct
variable {R X Y : Type*} [CommSemiring R]

/-- On full function spaces `X → R`, `Y → R`, and `X × Y → R`, every pair of extensive functionals
`μ` and `ν` determines the `R`-bilinear iterated slice product
`(μ ⊗̂ ν) h = ν (fun y ↦ μ (fun x ↦ h (x, y)))`. -/
@[expose] def piSliceProduct :
    Module.Dual R (X → R) →ₗ[R] Module.Dual R (Y → R) →ₗ[R] Module.Dual R (X × Y → R) where
  toFun μ :=
    { toFun := fun ν ↦ ν.comp
        ({ toFun := fun h y ↦ μ (fun x ↦ h (x, y))
           map_add' := fun _ _ ↦ funext fun _ ↦ map_add μ _ _
           map_smul' := fun r h ↦ funext fun y ↦ by
             simp only [RingHom.id_apply, Pi.smul_apply]; exact map_smul μ r _ } :
          (X × Y → R) →ₗ[R] (Y → R))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' μ₁ μ₂ := _root_.LinearMap.ext fun ν ↦ _root_.LinearMap.ext fun h ↦
    map_add ν (fun y ↦ μ₁ fun x ↦ h (x, y)) (fun y ↦ μ₂ fun x ↦ h (x, y))
  map_smul' r μ := _root_.LinearMap.ext fun ν ↦ _root_.LinearMap.ext fun h ↦ by
    simp only [RingHom.id_apply, _root_.LinearMap.coe_mk, AddHom.coe_mk,
      _root_.LinearMap.comp_apply, _root_.LinearMap.smul_apply]
    exact map_smul ν r fun y ↦ μ fun x ↦ h (x, y)

/-- Evaluating `PaperLib.LinearMap.piSliceProduct μ ν` at `h` gives
`ν (fun y ↦ μ (fun x ↦ h (x, y)))`. -/
@[simp, grind =] lemma piSliceProduct_apply (μ : Module.Dual R (X → R))
    (ν : Module.Dual R (Y → R)) (h : X × Y → R) :
    piSliceProduct μ ν h = ν fun y ↦ μ fun x ↦ h (x, y) := rfl

/-- **Finite-support Fubini theorem** on full function spaces: for all `w₁ : X →₀ R`,
`w₂ : Y →₀ R`, and `h : X × Y → R`,
`(μ_{w₁} ⊗̂ μ_{w₂})(h) = (μ_{w₂} ⊗̂ μ_{w₁})((y, x) ↦ h (x, y))`. -/
theorem piSliceProduct_toExtensive_comm (w₁ : X →₀ R) (w₂ : Y →₀ R) (h : X × Y → R) :
    piSliceProduct (Finsupp.toExtensive w₁) (Finsupp.toExtensive w₂) h =
      piSliceProduct (Finsupp.toExtensive w₂) (Finsupp.toExtensive w₁)
        (fun p : Y × X ↦ h (p.2, p.1)) := by
  simp only [piSliceProduct_apply, Finsupp.toExtensive_apply, _root_.Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, mul_comm (w₂ y) (w₁ x)]
end PiSliceProduct

end LinearMap

/-! ### Slice-Admissible Product Calculus and Lawvere–Schwartz Monoid Convolution -/

namespace Submodule

section SliceAdmissible
variable {R X Y : Type*} [CommSemiring R]

/-- Given submodules `A ⊆ (X → R)`, `B ⊆ (Y → R)`, and `C ⊆ (X × Y → R)` whose `y`-slices lie
in `A`, `μ : Module.Dual R A` is *slice-admissible* if `y ↦ μ (x ↦ h (x, y))` belongs to `B`
for every `h ∈ C`. -/
@[expose] def IsSliceAdmissible (A : Submodule R (X → R)) (B : Submodule R (Y → R))
    (C : Submodule R (X × Y → R)) (hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A)
    (μ : Module.Dual R A) : Prop :=
  ∀ h : C, (fun y ↦ μ ⟨fun x ↦ (h : X × Y → R) (x, y), hslice h.1 h.2 y⟩) ∈ B

/-- Characterization unfolding `PaperLib.Submodule.IsSliceAdmissible`. -/
@[grind =] lemma isSliceAdmissible_iff {A : Submodule R (X → R)} {B : Submodule R (Y → R)}
    {C : Submodule R (X × Y → R)} {hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A}
    {μ : Module.Dual R A} :
    IsSliceAdmissible A B C hslice μ ↔
      ∀ h : C, (fun y ↦ μ ⟨fun x ↦ (h : X × Y → R) (x, y), hslice h.1 h.2 y⟩) ∈ B := Iff.rfl

/-- Slice-admissibility is closed under `0`. -/
theorem IsSliceAdmissible.zero (A : Submodule R (X → R)) (B : Submodule R (Y → R))
    (C : Submodule R (X × Y → R)) (hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A) :
    IsSliceAdmissible A B C hslice 0 := fun _ ↦ B.zero_mem

/-- Slice-admissibility is closed under addition. -/
theorem IsSliceAdmissible.add {A : Submodule R (X → R)} {B : Submodule R (Y → R)}
    {C : Submodule R (X × Y → R)} {hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A}
    {μ₁ μ₂ : Module.Dual R A}
    (h₁ : IsSliceAdmissible A B C hslice μ₁) (h₂ : IsSliceAdmissible A B C hslice μ₂) :
    IsSliceAdmissible A B C hslice (μ₁ + μ₂) := fun h ↦ B.add_mem (h₁ h) (h₂ h)

/-- Slice-admissibility is closed under scalar multiplication. -/
theorem IsSliceAdmissible.smul {A : Submodule R (X → R)} {B : Submodule R (Y → R)}
    {C : Submodule R (X × Y → R)} {hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A}
    (r : R) {μ : Module.Dual R A} (hμ : IsSliceAdmissible A B C hslice μ) :
    IsSliceAdmissible A B C hslice (r • μ) := fun h ↦ B.smul_mem r (hμ h)

/-- The iterated slice product `μ ⊗̂ ν : Module.Dual R C` (`R`-linear in `ν`) associated to a
slice-admissible functional `μ : Module.Dual R A`. -/
@[expose] def sliceProduct (A : Submodule R (X → R)) (B : Submodule R (Y → R))
    (C : Submodule R (X × Y → R)) (hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A)
    (μ : Module.Dual R A) (hμ : IsSliceAdmissible A B C hslice μ) :
    Module.Dual R B →ₗ[R] Module.Dual R C where
  toFun ν := ν.comp
    ({ toFun := fun h ↦ ⟨fun y ↦ μ ⟨fun x ↦ (h : X × Y → R) (x, y), hslice h.1 h.2 y⟩, hμ h⟩
       map_add' := fun h₁ h₂ ↦ Subtype.ext <| funext fun y ↦
         map_add μ ⟨fun x ↦ (h₁ : X × Y → R) (x, y), hslice h₁.1 h₁.2 y⟩
           ⟨fun x ↦ (h₂ : X × Y → R) (x, y), hslice h₂.1 h₂.2 y⟩
       map_smul' := fun r h ↦ Subtype.ext <| funext fun y ↦ by
         simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]
         exact map_smul μ r ⟨fun x ↦ (h : X × Y → R) (x, y), hslice h.1 h.2 y⟩ } : C →ₗ[R] B)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `PaperLib.Submodule.sliceProduct` at `ν` and `h` iterates `μ` over slices then
applies `ν`. -/
@[simp, grind =] lemma sliceProduct_apply (A : Submodule R (X → R)) (B : Submodule R (Y → R))
    (C : Submodule R (X × Y → R)) (hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A)
    (μ : Module.Dual R A) (hμ : IsSliceAdmissible A B C hslice μ)
    (ν : Module.Dual R B) (h : C) :
    sliceProduct A B C hslice μ hμ ν h =
      ν ⟨fun y ↦ μ ⟨fun x ↦ (h : X × Y → R) (x, y), hslice h.1 h.2 y⟩, hμ h⟩ := rfl

/-- Additivity of `PaperLib.Submodule.sliceProduct` in the first factor `μ`. -/
theorem sliceProduct_add_left (A : Submodule R (X → R)) (B : Submodule R (Y → R))
    (C : Submodule R (X × Y → R)) (hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A)
    {μ₁ μ₂ : Module.Dual R A}
    (h₁ : IsSliceAdmissible A B C hslice μ₁) (h₂ : IsSliceAdmissible A B C hslice μ₂)
    (ν : Module.Dual R B) :
    sliceProduct A B C hslice (μ₁ + μ₂) (h₁.add h₂) ν =
      sliceProduct A B C hslice μ₁ h₁ ν + sliceProduct A B C hslice μ₂ h₂ ν := by
  ext h
  simp only [sliceProduct_apply, _root_.LinearMap.add_apply]
  exact map_add ν ⟨_, h₁ h⟩ ⟨_, h₂ h⟩

/-- Scalar homogeneity of `PaperLib.Submodule.sliceProduct` in the first factor `μ`. -/
theorem sliceProduct_smul_left (A : Submodule R (X → R)) (B : Submodule R (Y → R))
    (C : Submodule R (X × Y → R)) (hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A)
    (r : R) {μ : Module.Dual R A} (hμ : IsSliceAdmissible A B C hslice μ) (ν : Module.Dual R B) :
    sliceProduct A B C hslice (r • μ) (hμ.smul r) ν =
      r • sliceProduct A B C hslice μ hμ ν := by
  ext h
  simp only [sliceProduct_apply, _root_.LinearMap.smul_apply]
  exact map_smul ν r ⟨_, hμ h⟩

/-- Monotonicity preservation for `PaperLib.Submodule.sliceProduct` over a partially ordered
commutative semiring `R`: if `μ` and `ν` are monotone, then `μ ⊗̂ ν` is monotone. -/
theorem sliceProduct_mono [PartialOrder R] (A : Submodule R (X → R)) (B : Submodule R (Y → R))
    (C : Submodule R (X × Y → R)) (hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A)
    {μ : Module.Dual R A} (hμ : IsSliceAdmissible A B C hslice μ) (hμ_mono : Monotone μ)
    {ν : Module.Dual R B} (hν_mono : Monotone ν) :
    Monotone (sliceProduct A B C hslice μ hμ ν) :=
  fun _ _ hh ↦ hν_mono fun y ↦ hμ_mono fun x ↦ hh (x, y)

/-- Nonnegativity preservation for `PaperLib.Submodule.sliceProduct` over a partially ordered
commutative semiring `R`. -/
theorem sliceProduct_nonneg [PartialOrder R] (A : Submodule R (X → R)) (B : Submodule R (Y → R))
    (C : Submodule R (X × Y → R)) (hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A)
    {μ : Module.Dual R A} (hμ : IsSliceAdmissible A B C hslice μ)
    (hμ_pos : ∀ f : A, 0 ≤ f → 0 ≤ μ f) {ν : Module.Dual R B}
    (hν_pos : ∀ g : B, 0 ≤ g → 0 ≤ ν g) {h : C} (hh : 0 ≤ h) :
    0 ≤ sliceProduct A B C hslice μ hμ ν h := hν_pos _ fun y ↦ hμ_pos _ fun x ↦ hh (x, y)

/-- On `B = ⊤`, every functional `μ : Module.Dual R A` is slice-admissible. -/
theorem isSliceAdmissible_top (A : Submodule R (X → R)) (C : Submodule R (X × Y → R))
    (hslice : ∀ h ∈ C, ∀ y : Y, (fun x ↦ h (x, y)) ∈ A) (μ : Module.Dual R A) :
    IsSliceAdmissible A (⊤ : Submodule R (Y → R)) C hslice μ := fun _ ↦ _root_.Submodule.mem_top

/-- **Finite-support Fubini theorem** for `PaperLib.Submodule.sliceProduct` on `⊤`. -/
theorem sliceProduct_finsuppExtensive_comm (w₁ : X →₀ R) (w₂ : Y →₀ R) (h : X × Y → R) :
    sliceProduct (⊤ : Submodule R (X → R)) (⊤ : Submodule R (Y → R))
        (⊤ : Submodule R (X × Y → R)) (fun _ _ _ ↦ _root_.Submodule.mem_top)
        (finsuppExtensive (⊤ : Submodule R (X → R)) w₁) (isSliceAdmissible_top _ _ _ _)
        (finsuppExtensive (⊤ : Submodule R (Y → R)) w₂) ⟨h, _root_.Submodule.mem_top⟩ =
      sliceProduct (⊤ : Submodule R (Y → R)) (⊤ : Submodule R (X → R))
        (⊤ : Submodule R (Y × X → R)) (fun _ _ _ ↦ _root_.Submodule.mem_top)
        (finsuppExtensive (⊤ : Submodule R (Y → R)) w₂) (isSliceAdmissible_top _ _ _ _)
        (finsuppExtensive (⊤ : Submodule R (X → R)) w₁)
        ⟨fun p : Y × X ↦ h (p.2, p.1), _root_.Submodule.mem_top⟩ := by
  simpa only [sliceProduct_apply, finsuppExtensive_apply,
    LinearMap.piSliceProduct_apply, Finsupp.toExtensive_apply] using
    LinearMap.piSliceProduct_toExtensive_comm w₁ w₂ h
end SliceAdmissible

private def sliceWitnessC : Submodule ℝ (Fin 2 × Fin 2 → ℝ) where
  carrier := {h | h (0, 0) = h (0, 1)}
  zero_mem' := rfl
  add_mem' {_ _} h₁ h₂ := congrArg₂ (· + ·) h₁ h₂
  smul_mem' r {_} h := congrArg (r * ·) h

/-- Nonzero positive and negative witnesses on `Fin 2 × Fin 2 → ℝ` for
`PaperLib.Submodule.IsSliceAdmissible`. -/
theorem exists_nontrivial_isSliceAdmissible_and_not :
    ∃ (B : Submodule ℝ (Fin 2 → ℝ)) (C : Submodule ℝ (Fin 2 × Fin 2 → ℝ))
      (hslice : ∀ h ∈ C, ∀ y : Fin 2, (fun x ↦ h (x, y)) ∈ (⊤ : Submodule ℝ (Fin 2 → ℝ))),
      (∃ μ : Module.Dual ℝ (⊤ : Submodule ℝ (Fin 2 → ℝ)),
        μ ≠ 0 ∧ IsSliceAdmissible ⊤ B C hslice μ) ∧
      (∃ μ : Module.Dual ℝ (⊤ : Submodule ℝ (Fin 2 → ℝ)),
        ¬ IsSliceAdmissible ⊤ B C hslice μ) := by
  refine ⟨_root_.Submodule.span ℝ {1}, sliceWitnessC, fun _ _ _ ↦ _root_.Submodule.mem_top, ?_, ?_⟩
  · refine ⟨diracLinearMap (⊤ : Submodule ℝ (Fin 2 → ℝ)) 0, fun h0 ↦ ?_, fun h ↦ ?_⟩
    · have h1 := DFunLike.congr_fun h0 ⟨1, _root_.Submodule.mem_top⟩; simp at h1
    · rw [_root_.Submodule.mem_span_singleton]
      refine ⟨(h : Fin 2 × Fin 2 → ℝ) (0, 0), funext fun y ↦ ?_⟩
      have hh : (h : Fin 2 × Fin 2 → ℝ) (0, 0) = (h : Fin 2 × Fin 2 → ℝ) (0, 1) := h.2
      fin_cases y
      · simp
      · simpa only [Fin.mk_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
          diracLinearMap_apply] using hh
  · refine ⟨diracLinearMap (⊤ : Submodule ℝ (Fin 2 → ℝ)) 1, fun h ↦ ?_⟩
    let h₀ : sliceWitnessC := ⟨fun p ↦ if p = (1, 0) then 1 else 0, by simp [sliceWitnessC]⟩
    have hm := h h₀; rw [_root_.Submodule.mem_span_singleton] at hm; obtain ⟨c, hc⟩ := hm
    have hc0 : c = 1 := by simpa [h₀] using congr_fun hc 0
    have hc1 : c = 0 := by simpa [h₀] using congr_fun hc 1
    exact one_ne_zero (hc0.symm.trans hc1)

section BiTranslationInvariant
/-- An `R`-submodule `A ⊆ (G → R)` over a multiplicative type `G` is *two-sided
translation-invariant* if for every `f ∈ A` and `g : G`, both `fun x ↦ f (g * x)` and
`fun x ↦ f (x * g)` belong to `A`. -/
class IsBiTranslationInvariant (G : Type*) [Mul G] {R : Type*} [Semiring R]
    (A : Submodule R (G → R)) : Prop where
  /-- Closure of `A` under left translation `L_g f (x) = f (g * x)`. -/
  left_mem : ∀ ⦃f : G → R⦄, f ∈ A → ∀ g : G, (fun x ↦ f (g * x)) ∈ A
  /-- Closure of `A` under right translation `R_g f (x) = f (x * g)`. -/
  right_mem : ∀ ⦃f : G → R⦄, f ∈ A → ∀ g : G, (fun x ↦ f (x * g)) ∈ A

/-- Explicit equivalence unfolding `PaperLib.Submodule.IsBiTranslationInvariant`. -/
theorem isBiTranslationInvariant_iff (G : Type*) [Mul G] {R : Type*} [Semiring R]
    (A : Submodule R (G → R)) :
    IsBiTranslationInvariant G A ↔
      (∀ ⦃f : G → R⦄, f ∈ A → ∀ g : G, (fun x ↦ f (g * x)) ∈ A) ∧
      (∀ ⦃f : G → R⦄, f ∈ A → ∀ g : G, (fun x ↦ f (x * g)) ∈ A) :=
  ⟨fun h ↦ ⟨h.left_mem, h.right_mem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The full function space `⊤ : Submodule R (G → R)` is two-sided translation-invariant. -/
instance instIsBiTranslationInvariantTop (G R : Type*) [Mul G] [Semiring R] :
    IsBiTranslationInvariant G (⊤ : Submodule R (G → R)) where
  left_mem _ _ _ := _root_.Submodule.mem_top
  right_mem _ _ _ := _root_.Submodule.mem_top

/-- The zero submodule `⊥ : Submodule R (G → R)` is two-sided translation-invariant. -/
instance instIsBiTranslationInvariantBot (G R : Type*) [Mul G] [Semiring R] :
    IsBiTranslationInvariant G (⊥ : Submodule R (G → R)) where
  left_mem _ hf _ := by rw [_root_.Submodule.mem_bot] at hf ⊢; subst hf; rfl
  right_mem _ hf _ := by rw [_root_.Submodule.mem_bot] at hf ⊢; subst hf; rfl

/-- Nontrivial positive witness: `(⊤ : Submodule ℝ (ℕ → ℝ))` is nonzero and two-sided
translation-invariant under multiplication on `ℕ`. -/
theorem exists_nontrivial_isBiTranslationInvariant :
    ∃ A : Submodule ℝ (ℕ → ℝ), A ≠ ⊥ ∧ IsBiTranslationInvariant ℕ A :=
  ⟨⊤, top_ne_bot, inferInstance⟩

/-- Nontrivial negative witness: the kernel of point-evaluation at `1 : ℕ` in `ℕ → ℝ` is not
two-sided translation-invariant under multiplication on `ℕ`. -/
theorem exists_nontrivial_not_isBiTranslationInvariant :
    ∃ A : Submodule ℝ (ℕ → ℝ), ¬ IsBiTranslationInvariant ℕ A := by
  refine ⟨_root_.LinearMap.ker (_root_.LinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 1), fun h ↦ ?_⟩
  have hf : (⇑(Finsupp.single (0 : ℕ) (1 : ℝ)) : ℕ → ℝ) ∈
      _root_.LinearMap.ker (_root_.LinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 1) := by simp
  have hL := h.left_mem hf 0; simp at hL
end BiTranslationInvariant

section ConvolutionSemiring
variable {R G : Type*} [CommSemiring R] [Monoid G]

/-- Right-translation endomorphism `R_y : A →ₗ[R] A` (`(R_y f)(x) = f (x * y)`) on a two-sided
translation-invariant submodule `A ⊆ (G → R)`. -/
@[expose] def rightTranslate (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] (y : G) :
    A →ₗ[R] A where
  toFun f := ⟨fun x ↦ (f : G → R) (x * y), IsBiTranslationInvariant.right_mem f.2 y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.Submodule.rightTranslate`. -/
lemma rightTranslate_def (A : Submodule R (G → R)) [IsBiTranslationInvariant G A]
    (y : G) (f : A) :
    rightTranslate A y f =
      ⟨fun x ↦ (f : G → R) (x * y), IsBiTranslationInvariant.right_mem f.2 y⟩ := rfl

/-- Pointwise evaluation of `rightTranslate A y f` at `x` gives `(f : G → R) (x * y)`. -/
@[simp, grind =] lemma coe_rightTranslate_apply (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] (y : G) (f : A) (x : G) :
    (rightTranslate A y f : G → R) x = (f : G → R) (x * y) := rfl

/-- An extensive functional `μ : Module.Dual R A` is *convolution-admissible* if the shifted
integral `fun y ↦ μ (R_y f)` belongs to `A` for every `f ∈ A`. -/
@[expose] def IsConvAdmissible (A : Submodule R (G → R)) [IsBiTranslationInvariant G A]
    (μ : Module.Dual R A) : Prop :=
  ∀ f : A, (fun y ↦ μ (rightTranslate A y f)) ∈ A

/-- Characterization unfolding `PaperLib.Submodule.IsConvAdmissible`. -/
@[grind =] lemma isConvAdmissible_iff {A : Submodule R (G → R)}
    [IsBiTranslationInvariant G A] {μ : Module.Dual R A} :
    IsConvAdmissible A μ ↔ ∀ f : A, (fun y ↦ μ (rightTranslate A y f)) ∈ A := Iff.rfl

/-- The `R`-submodule of convolution-admissible extensive quantities on `A`. -/
@[expose] def convExtensive (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] :
    Submodule R (Module.Dual R A) where
  carrier := {μ | IsConvAdmissible A μ}
  zero_mem' := fun _ ↦ A.zero_mem
  add_mem' {_ _} h₁ h₂ f := A.add_mem (h₁ f) (h₂ f)
  smul_mem' r {_} h f := A.smul_mem r (h f)

/-- Membership in `convExtensive A` is equivalent to `IsConvAdmissible A`. -/
@[simp, grind =] lemma mem_convExtensive_iff {A : Submodule R (G → R)}
    [IsBiTranslationInvariant G A] {μ : Module.Dual R A} :
    μ ∈ convExtensive A ↔ IsConvAdmissible A μ := Iff.rfl

/-- The `R`-linear shift operator `F_μ : A →ₗ[R] A` sending `f` to `fun y ↦ μ (R_y f)`. -/
@[expose] def convShift (A : Submodule R (G → R)) [IsBiTranslationInvariant G A]
    (μ : convExtensive A) : A →ₗ[R] A where
  toFun f := ⟨fun y ↦ μ.1 (rightTranslate A y f), μ.2 f⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by simp [map_add]
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by simp [map_smul]

/-- Definitional unfolding of `PaperLib.Submodule.convShift`. -/
lemma convShift_def (A : Submodule R (G → R)) [IsBiTranslationInvariant G A]
    (μ : convExtensive A) (f : A) :
    convShift A μ f = ⟨fun y ↦ μ.1 (rightTranslate A y f), μ.2 f⟩ := rfl

/-- Pointwise evaluation of `convShift A μ f` at `y` gives `μ.1 (rightTranslate A y f)`. -/
@[simp, grind =] lemma coe_convShift_apply (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] (μ : convExtensive A) (f : A) (y : G) :
    (convShift A μ f : G → R) y = μ.1 (rightTranslate A y f) := rfl

private lemma convShift_rightTranslate (A : Submodule R (G → R)) [IsBiTranslationInvariant G A]
    (μ : convExtensive A) (z : G) (f : A) :
    convShift A μ (rightTranslate A z f) = rightTranslate A z (convShift A μ f) := by
  apply Subtype.ext; funext y; simp only [coe_convShift_apply, coe_rightTranslate_apply]
  congr 1; apply Subtype.ext; funext x; exact congrArg (f : G → R) (mul_assoc x y z)

/-- Lawvere–Schwartz convolution `(μ * ν) f = ν (fun y ↦ μ (R_y f))` on `convExtensive A`. -/
instance instMulConvExtensive (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] :
    Mul (convExtensive A) where
  mul μ ν := ⟨ν.1.comp (convShift A μ), fun f ↦ by
    have hEq : (fun z ↦ ν.1 (convShift A μ (rightTranslate A z f))) =
        (convShift A ν (convShift A μ f) : G → R) := by
      funext z; simp [convShift_rightTranslate]
    exact hEq ▸ ν.2 (convShift A μ f)⟩

/-- Evaluating the convolution product `μ * ν` at `f` gives `ν.1 (convShift A μ f)`. -/
@[simp, grind =] lemma coe_convExtensive_mul_apply (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] (μ ν : convExtensive A) (f : A) :
    ((μ * ν : convExtensive A) : Module.Dual R A) f = ν.1 (convShift A μ f) := rfl

/-- Multiplicative unit `1 = δ_1^A` on `convExtensive A`. -/
instance instOneConvExtensive (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] :
    One (convExtensive A) where
  one := ⟨diracLinearMap A 1, fun f ↦ by
    have hEq : (fun y ↦ diracLinearMap A 1 (rightTranslate A y f)) = (f : G → R) := by
      funext y; simp
    exact hEq ▸ f.2⟩

/-- The underlying dual functional of `1 : convExtensive A` is `diracLinearMap A 1`. -/
@[simp] lemma coe_convExtensive_one (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] :
    ((1 : convExtensive A) : Module.Dual R A) = diracLinearMap A 1 := rfl

/-- Unital associative `Semiring` structure on `convExtensive A`. -/
instance instSemiringConvExtensive (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] : Semiring (convExtensive A) :=
  { (convExtensive A).addCommMonoid, instMulConvExtensive A, instOneConvExtensive A with
    left_distrib := fun _ _ _ ↦ Subtype.ext <| _root_.LinearMap.ext fun _ ↦ by simp
    right_distrib := fun μ ν ρ ↦ Subtype.ext <| _root_.LinearMap.ext fun f ↦ by
      have h : convShift A (μ + ν) f = convShift A μ f + convShift A ν f :=
        Subtype.ext <| funext fun _ ↦ rfl
      simp [h, map_add]
    zero_mul := fun μ ↦ Subtype.ext <| _root_.LinearMap.ext fun f ↦ by
      have h0 : convShift A 0 f = 0 := Subtype.ext <| funext fun _ ↦ rfl
      simp [h0]
    mul_zero := fun _ ↦ Subtype.ext <| _root_.LinearMap.ext fun _ ↦ by simp
    mul_assoc := fun μ ν ρ ↦ Subtype.ext <| _root_.LinearMap.ext fun f ↦ by
      simp only [coe_convExtensive_mul_apply]; congr 1; apply Subtype.ext; funext z
      simp [convShift_rightTranslate]
    one_mul := fun μ ↦ Subtype.ext <| _root_.LinearMap.ext fun f ↦ by
      simp only [coe_convExtensive_mul_apply]; congr 1; apply Subtype.ext; funext y; simp
    mul_one := fun μ ↦ Subtype.ext <| _root_.LinearMap.ext fun f ↦ by
      simp only [coe_convExtensive_mul_apply, coe_convExtensive_one, diracLinearMap_apply,
        coe_convShift_apply]; congr 1; apply Subtype.ext; funext x; simp }

/-- Unital associative `R`-algebra structure on `convExtensive A`. -/
instance instAlgebraConvExtensive (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] : Algebra R (convExtensive A) :=
  Algebra.ofModule
    (fun r μ ν ↦ Subtype.ext <| _root_.LinearMap.ext fun f ↦ by
      have hr : convShift A (r • μ) f = r • convShift A μ f :=
        Subtype.ext <| funext fun _ ↦ rfl
      simp [hr])
    (fun _ _ _ ↦ Subtype.ext <| _root_.LinearMap.ext fun _ ↦ by simp)

/-- **Multiplicativity of total mass**: when `1 ∈ A`, `(μ * ν)(1) = μ(1) * ν(1)`. -/
theorem coe_convExtensive_mul_apply_one (A : Submodule R (G → R)) [IsBiTranslationInvariant G A]
    (h1 : (1 : G → R) ∈ A) (μ ν : convExtensive A) :
    ((μ * ν : convExtensive A) : Module.Dual R A) ⟨1, h1⟩ =
      (μ : Module.Dual R A) ⟨1, h1⟩ * (ν : Module.Dual R A) ⟨1, h1⟩ := by
  rw [coe_convExtensive_mul_apply]
  have hshift : convShift A μ ⟨1, h1⟩ = (μ.1 ⟨1, h1⟩) • ⟨1, h1⟩ := by
    apply Subtype.ext; funext y
    simp only [coe_convShift_apply, SetLike.val_smul, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one]; congr 1
  rw [hshift, map_smul, smul_eq_mul]

/-- **Monotonicity preservation** of extensive convolution over a partially ordered commutative
semiring `R`: if `μ` and `ν` are monotone on `A`, then `μ * ν` is monotone on `A`. -/
theorem convExtensive_mul_mono [PartialOrder R] (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] {μ ν : convExtensive A}
    (hμ : Monotone (μ : Module.Dual R A)) (hν : Monotone (ν : Module.Dual R A)) :
    Monotone ((μ * ν : convExtensive A) : Module.Dual R A) :=
  fun _ _ hf ↦ hν fun y ↦ hμ fun x ↦ hf (x * y)

/-- **Nonnegativity preservation** of extensive convolution over a partially ordered commutative
semiring `R`. -/
theorem convExtensive_mul_nonneg [PartialOrder R] (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] {μ ν : convExtensive A}
    (hμ : ∀ f : A, 0 ≤ f → 0 ≤ (μ : Module.Dual R A) f)
    (hν : ∀ f : A, 0 ≤ f → 0 ≤ (ν : Module.Dual R A) f) {f : A} (hf : 0 ≤ f) :
    0 ≤ ((μ * ν : convExtensive A) : Module.Dual R A) f :=
  hν _ fun y ↦ hμ _ fun x ↦ hf (x * y)

/-- The Dirac point-evaluation `δ_g^A` as an element of `convExtensive A`. -/
@[expose] def convDirac (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] (g : G) :
    convExtensive A := ⟨diracLinearMap A g, fun f ↦ IsBiTranslationInvariant.left_mem f.2 g⟩

/-- Definitional unfolding of `PaperLib.Submodule.convDirac`. -/
lemma convDirac_def (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] (g : G) :
    convDirac A g = ⟨diracLinearMap A g, fun f ↦ IsBiTranslationInvariant.left_mem f.2 g⟩ := rfl

/-- The underlying dual functional of `convDirac A g` is `diracLinearMap A g`. -/
@[simp, grind =] lemma coe_convDirac (A : Submodule R (G → R)) [IsBiTranslationInvariant G A]
    (g : G) : (convDirac A g : Module.Dual R A) = diracLinearMap A g := rfl

/-- The Dirac functional at `1 : G` is the multiplicative unit of `convExtensive A`. -/
@[simp] theorem convDirac_one (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] :
    convDirac A 1 = 1 := rfl

/-- Convolution of Dirac functionals satisfies `δ_g^A * δ_h^A = δ_{g * h}^A`. -/
@[simp] theorem convDirac_mul (A : Submodule R (G → R)) [IsBiTranslationInvariant G A]
    (g h : G) : convDirac A g * convDirac A h = convDirac A (g * h) :=
  Subtype.ext <| _root_.LinearMap.ext fun f ↦ by simp

/-- Bundled monoid homomorphism `g ↦ δ_g^A : G →* convExtensive A`. -/
@[expose] def convDiracMonoidHom (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] :
    G →* convExtensive A where
  toFun := convDirac A
  map_one' := rfl
  map_mul' := convDirac_mul A

/-- Evaluating `convDiracMonoidHom A` at `g` gives `convDirac A g`. -/
@[simp, grind =] lemma convDiracMonoidHom_apply (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] (g : G) : convDiracMonoidHom A g = convDirac A g := rfl

/-- Canonical `R`-algebra homomorphism `MonoidAlgebra R G →ₐ[R] convExtensive A` induced by
`PaperLib.Submodule.convDiracMonoidHom`. -/
@[expose] noncomputable def monoidAlgebraToConvExtensive (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] : MonoidAlgebra R G →ₐ[R] convExtensive A :=
  MonoidAlgebra.lift R (convExtensive A) G (convDiracMonoidHom A)

/-- Definitional unfolding of `PaperLib.Submodule.monoidAlgebraToConvExtensive`. -/
lemma monoidAlgebraToConvExtensive_def (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] :
    monoidAlgebraToConvExtensive A =
      MonoidAlgebra.lift R (convExtensive A) G (convDiracMonoidHom A) := rfl

/-- The underlying linear functional of `monoidAlgebraToConvExtensive A w` equals
`finsuppExtensive A w.coeff`. -/
@[simp, grind =] theorem coe_monoidAlgebraToConvExtensive (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] (w : MonoidAlgebra R G) :
    (monoidAlgebraToConvExtensive A w : Module.Dual R A) = finsuppExtensive A w.coeff := by
  ext f
  rw [monoidAlgebraToConvExtensive, MonoidAlgebra.lift_apply, finsuppExtensive_apply,
    _root_.Finsupp.sum, _root_.Submodule.coe_sum, _root_.LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun g _ ↦ by simp

/-- A basis element `MonoidAlgebra.single g r` maps to `r • convDirac A g`. -/
@[simp] theorem monoidAlgebraToConvExtensive_single (A : Submodule R (G → R))
    [IsBiTranslationInvariant G A] (g : G) (r : R) :
    monoidAlgebraToConvExtensive A (MonoidAlgebra.single g r) = r • convDirac A g := by
  simp [monoidAlgebraToConvExtensive]

/-- On `A = (⊤ : Submodule R (G → R))`, `monoidAlgebraToConvExtensive` is injective for every
monoid `G`. -/
theorem monoidAlgebraToConvExtensive_top_injective :
    Function.Injective (monoidAlgebraToConvExtensive (⊤ : Submodule R (G → R))) := by
  intro w₁ w₂ hw
  have hcoe : (finsuppExtensive (⊤ : Submodule R (G → R)) w₁.coeff) =
      (finsuppExtensive (⊤ : Submodule R (G → R)) w₂.coeff) := by
    simpa using congrArg Subtype.val hw
  have hext : Finsupp.toExtensive w₁.coeff = Finsupp.toExtensive w₂.coeff := by
    ext f
    simpa [← comp_subtype_toExtensive] using DFunLike.congr_fun hcoe ⟨f, _root_.Submodule.mem_top⟩
  ext g; exact DFunLike.congr_fun (Finsupp.toExtensive_injective hext) g
end ConvolutionSemiring

section ConvolutionRing
variable {R G : Type*} [CommRing R] [Monoid G]

/-- Unital associative `Ring` structure on `convExtensive A` over a commutative ring `R`. -/
instance instRingConvExtensive (A : Submodule R (G → R)) [IsBiTranslationInvariant G A] :
    Ring (convExtensive A) :=
  { (convExtensive A).addCommGroup, instSemiringConvExtensive A with }
end ConvolutionRing

private instance instIsBiTranslationInvariantRangeFinsuppInt :
    IsBiTranslationInvariant (Multiplicative ℤ)
      (_root_.LinearMap.range (Finsupp.lcoeFun (R := ℚ) (α := Multiplicative ℤ) (M := ℚ))) where
  left_mem := by
    rintro _ ⟨w, rfl⟩ g; refine ⟨w.comapDomain (g * ·) (mul_right_injective g).injOn, ?_⟩
    ext x; exact Finsupp.comapDomain_apply (g * ·) w (mul_right_injective g).injOn x
  right_mem := by
    rintro _ ⟨w, rfl⟩ g; refine ⟨w.comapDomain (· * g) (mul_left_injective g).injOn, ?_⟩
    ext x; exact Finsupp.comapDomain_apply (· * g) w (mul_left_injective g).injOn x

/-- Nonzero positive and negative witnesses on finitely supported functions on `Multiplicative ℤ`
for `PaperLib.Submodule.IsConvAdmissible`. -/
theorem exists_nontrivial_isConvAdmissible_and_not :
    ∃ (A : Submodule ℚ (Multiplicative ℤ → ℚ))
      (_ : IsBiTranslationInvariant (Multiplicative ℤ) A),
      (∃ μ : Module.Dual ℚ A, μ ≠ 0 ∧ IsConvAdmissible A μ) ∧
      (∃ μ : Module.Dual ℚ A, ¬ IsConvAdmissible A μ) := by
  let fMap : (Multiplicative ℤ →₀ ℚ) →ₗ[ℚ] (Multiplicative ℤ → ℚ) := Finsupp.lcoeFun
  let A := _root_.LinearMap.range fMap; refine ⟨A, inferInstance, ?_, ?_⟩
  · refine ⟨diracLinearMap A 1, fun h0 ↦ ?_, (convDirac A 1).2⟩
    have h1 := DFunLike.congr_fun h0 ⟨fMap (Finsupp.single 1 1), ⟨_, rfl⟩⟩
    change (Finsupp.single (1 : Multiplicative ℤ) (1 : ℚ)) 1 = 0 at h1; simp at h1
  · let e : (Multiplicative ℤ →₀ ℚ) ≃ₗ[ℚ] A :=
      LinearEquiv.ofInjective fMap fun w₁ w₂ h ↦ by ext x; exact congr_fun h x
    let sumMap : (Multiplicative ℤ →₀ ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun w ↦ Finsupp.toExtensive w 1
        map_add' := fun w₁ w₂ ↦ by simp [map_add]
        map_smul' := fun r w ↦ by simp [map_smul] }
    refine ⟨sumMap.comp e.symm.toLinearMap, fun hμ ↦ ?_⟩
    let f₀ : A := ⟨fMap (Finsupp.single 1 1), ⟨Finsupp.single 1 1, rfl⟩⟩
    have hmem := hμ f₀
    have hconst : (fun y : Multiplicative ℤ ↦
        (sumMap.comp e.symm.toLinearMap) (rightTranslate A y f₀)) = fun _ ↦ (1 : ℚ) := by
      funext y
      have he : e.symm (rightTranslate A y f₀) = Finsupp.single y⁻¹ 1 := by
        apply e.injective; rw [e.apply_symm_apply]; apply Subtype.ext; funext x
        change (Finsupp.single (1 : Multiplicative ℤ) (1 : ℚ)) (x * y) =
          (Finsupp.single y⁻¹ (1 : ℚ)) x
        classical simp only [Finsupp.single_apply]; congr 1; apply propext
        rw [eq_comm, mul_eq_one_iff_eq_inv, eq_comm]
      simp [sumMap, he]
    rw [hconst] at hmem; obtain ⟨w, hw⟩ := hmem
    have : Infinite (Multiplicative ℤ) :=
      Infinite.of_injective (Multiplicative.ofAdd : ℤ ≃ Multiplicative ℤ)
        Multiplicative.ofAdd.injective
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset w.support
    have hz1 : w z = 1 := congr_fun hw z
    rw [Finsupp.notMem_support_iff.mp hz] at hz1; exact zero_ne_one hz1

end Submodule

namespace MonoidAlgebra

section FiniteConvDuality
/-- When `G` is a finite monoid, `PaperLib.Submodule.monoidAlgebraToConvExtensive` on `⊤` upgrades
to an explicit `R`-algebra isomorphism
`MonoidAlgebra R G ≃ₐ[R] PaperLib.Submodule.convExtensive (⊤ : Submodule R (G → R))` without any
`DecidableEq G` assumption. -/
@[expose] noncomputable def toConvExtensiveAlgEquiv (R G : Type*)
    [CommSemiring R] [Monoid G] [Fintype G] :
    MonoidAlgebra R G ≃ₐ[R] Submodule.convExtensive (⊤ : Submodule R (G → R)) :=
  AlgEquiv.ofLinearEquiv
    { __ := (Submodule.monoidAlgebraToConvExtensive (⊤ : Submodule R (G → R))).toLinearMap
      invFun := fun μ ↦ _root_.MonoidAlgebra.ofCoeff
        ((Finsupp.toExtensiveLinearEquiv R G).symm
          (μ.1.comp _root_.Submodule.topEquiv.symm.toLinearMap))
      left_inv := fun w ↦ by
        ext g
        have hEq : ((Submodule.monoidAlgebraToConvExtensive (⊤ : Submodule R (G → R)) w :
              Module.Dual R (⊤ : Submodule R (G → R))).comp
              _root_.Submodule.topEquiv.symm.toLinearMap) =
            Finsupp.toExtensive w.coeff := by
          ext f
          rw [_root_.LinearMap.comp_apply, Submodule.coe_monoidAlgebraToConvExtensive,
            ← Submodule.comp_subtype_toExtensive]
          rfl
        change ((Finsupp.toExtensiveLinearEquiv R G).symm
          ((Submodule.monoidAlgebraToConvExtensive (⊤ : Submodule R (G → R)) w :
            Module.Dual R (⊤ : Submodule R (G → R))).comp
            _root_.Submodule.topEquiv.symm.toLinearMap)) g = w.coeff g
        rw [hEq, ← Finsupp.toExtensiveLinearEquiv_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun μ ↦ by
        let μ' : Module.Dual R (G → R) := μ.1.comp _root_.Submodule.topEquiv.symm.toLinearMap
        apply Subtype.ext; ext ⟨f, _⟩
        have h1 := DFunLike.congr_fun ((Finsupp.toExtensiveLinearEquiv R G).apply_symm_apply μ') f
        calc
          ((Submodule.monoidAlgebraToConvExtensive (⊤ : Submodule R (G → R))
              (_root_.MonoidAlgebra.ofCoeff ((Finsupp.toExtensiveLinearEquiv R G).symm μ')) :
              Module.Dual R (⊤ : Submodule R (G → R))) ⟨f, _root_.Submodule.mem_top⟩)
            = Finsupp.toExtensive ((Finsupp.toExtensiveLinearEquiv R G).symm μ') f := by
                rw [Submodule.coe_monoidAlgebraToConvExtensive,
                  ← Submodule.comp_subtype_toExtensive]; rfl
          _ = μ' f := h1
          _ = μ.1 ⟨f, _root_.Submodule.mem_top⟩ := rfl }
    ((Submodule.monoidAlgebraToConvExtensive (⊤ : Submodule R (G → R))).map_one)
    ((Submodule.monoidAlgebraToConvExtensive (⊤ : Submodule R (G → R))).map_mul)

variable {R G : Type*} [CommSemiring R] [Monoid G] [Fintype G]

/-- Forward evaluation of `PaperLib.MonoidAlgebra.toConvExtensiveAlgEquiv` agrees with
`PaperLib.Submodule.monoidAlgebraToConvExtensive` on `⊤`. -/
@[simp] theorem toConvExtensiveAlgEquiv_apply (w : MonoidAlgebra R G) :
    toConvExtensiveAlgEquiv R G w =
      Submodule.monoidAlgebraToConvExtensive (⊤ : Submodule R (G → R)) w := rfl

/-- The underlying algebra homomorphism of `PaperLib.MonoidAlgebra.toConvExtensiveAlgEquiv` is
`PaperLib.Submodule.monoidAlgebraToConvExtensive` on `⊤`. -/
@[simp] theorem toAlgHom_toConvExtensiveAlgEquiv :
    (toConvExtensiveAlgEquiv R G).toAlgHom =
      Submodule.monoidAlgebraToConvExtensive (⊤ : Submodule R (G → R)) := rfl

/-- The `g`-th coefficient of `(toConvExtensiveAlgEquiv R G).symm μ` evaluates `μ` at the
indicator `Finsupp.single g 1`. -/
@[simp] theorem coeff_toConvExtensiveAlgEquiv_symm_apply
    (μ : Submodule.convExtensive (⊤ : Submodule R (G → R))) (g : G) :
    ((toConvExtensiveAlgEquiv R G).symm μ).coeff g =
      (μ : Module.Dual R (⊤ : Submodule R (G → R)))
        ⟨⇑(Finsupp.single g (1 : R)), _root_.Submodule.mem_top⟩ := by
  change (Finsupp.toExtensiveLinearEquiv R G).symm
      (μ.1.comp _root_.Submodule.topEquiv.symm.toLinearMap) g = _
  rw [Finsupp.toExtensiveLinearEquiv_symm_apply]; rfl
end FiniteConvDuality

end MonoidAlgebra

end PaperLib

end
