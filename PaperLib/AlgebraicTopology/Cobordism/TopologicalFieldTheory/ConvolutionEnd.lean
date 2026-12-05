module

public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.CircleTrace
public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.DijkgraafWitten
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.CategoryTheory.Preadditive.Schur

/-!
# Convolution Frobenius Algebras on Endomorphisms of Frobenius Monoid Objects

This module develops the convolution algebra $\mathrm{End}_{\mathrm{conv}}(B)$ on endomorphisms
of an internal Frobenius monoid object $B$ in a monoidal or braided monoidal category, the braided
Abrams--Kock theorem without ambient symmetry, the convolution trace and Frobenius transpose,
multiplicity-free biproduct decompositions, the simple-current graded convolution isomorphism
$\mathrm{End}_{\mathrm{conv}}(B) \cong k[G]$, and a concrete witness in
$\mathrm{Rep}_{\mathbb{Q}}(C_2)$.

## Main definitions

- `PaperLib.CategoryTheory.FrobConvEnd` (`instRing`, `instCommRing`, `instAlgebra`,
  `homLinearEquiv`), `PaperLib.CategoryTheory.frobTranspose`, `PaperLib.CategoryTheory.convTrace`,
  `PaperLib.CategoryTheory.convTraceSimple`, `PaperLib.CategoryTheory.convPairing`,
  `PaperLib.CategoryTheory.biproductProj`, `PaperLib.CategoryTheory.frobConvEndEquivPi`,
  `PaperLib.CategoryTheory.simpleCurrentConvEquiv`
- `PaperLib.CategoryTheory.zmodTwoGradedRep`, `PaperLib.CategoryTheory.zmodTwoGradedFrobObj`,
  `PaperLib.CategoryTheory.zmodTwoUnitEquiv`, `PaperLib.CategoryTheory.zmodTwoGradedConvEquiv`

## Main results

- `PaperLib.CategoryTheory.isCommComonObj_of_braided_commFrobenius`,
  `PaperLib.CategoryTheory.isCommMonObj_of_braided_cocommFrobenius`,
  `PaperLib.CategoryTheory.frobTranspose_eq_leftMate`,
  `PaperLib.CategoryTheory.frobTranspose_frobTranspose`,
  `PaperLib.CategoryTheory.convPairing_eq_circleTrace`,
  `PaperLib.CategoryTheory.isSymmetricFrobeniusFunctional_convTrace`
- `PaperLib.CategoryTheory.frobTraceForm_nondegenerate_of_biproduct`,
  `PaperLib.CategoryTheory.isSymmetricFrobeniusFunctional_convTrace_of_biproduct`,
  `PaperLib.CategoryTheory.simpleCurrent_isIso_mul_comp`,
  `PaperLib.CategoryTheory.convTrace_eq_sq_mul_identityTrace`,
  `PaperLib.CategoryTheory.convTrace_eq_identityTrace_of_one`,
  `PaperLib.CategoryTheory.isSymmetricFrobeniusFunctional_convTrace_of_simpleCurrent`
- `PaperLib.CategoryTheory.convTrace_zmodTwoGraded_eq_identityTrace`,
  `PaperLib.CategoryTheory.isSymmetricFrobeniusFunctional_convTrace_zmodTwoGraded`,
  `PaperLib.CategoryTheory.nontrivial_frobConvEnd_zmodTwoGraded`

## References

- Lowell Abrams, *Two-dimensional topological quantum field theories and Frobenius algebras*,
  J. Knot Theory Ramifications 5 (1996), 569--587, `doi:10.1142/s0218216596000333`.
- Joachim Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*,
  Cambridge University Press, 2004, ISBN 0-521-83267-5, `doi:10.1017/cbo9780511615443`.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189,
  Springer, 1999, `doi:10.1007/978-1-4612-0525-8`.

## Tags

Frobenius monoid object, convolution algebra, Abrams-Kock theorem, Frobenius functional,
simple currents, topological field theory
-/

public section

universe w v u

section
open _root_.CategoryTheory
open MonoidalCategory
open scoped MonObj ComonObj

namespace PaperLib.CategoryTheory

/-! ### 1. Frobenius Identities and the Braided Abrams--Kock Theorem -/

section FrobeniusExpansions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Left Frobenius expansion of comultiplication. -/
theorem comul_eq_left_frobenius (B : C) [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] :
    Δ[B] = (λ_ B).inv ≫ (η[B] ≫ Δ[B]) ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] := by
  calc Δ[B] = (λ_ B).inv ≫ (η[B] ▷ B ≫ μ[B]) ≫ Δ[B] := by rw [MonObj.one_mul, Iso.inv_hom_id_assoc]
    _ = (λ_ B).inv ≫ η[B] ▷ B ≫ FrobeniusMonObj.left B := by
        rw [Category.assoc, ← FrobeniusMonObj.left_eq_mul_comp_comul]
    _ = _ := by rw [FrobeniusMonObj.left_def, comp_whiskerRight_assoc]

/-- Right Frobenius expansion of comultiplication. -/
theorem comul_eq_right_frobenius (B : C) [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] :
    Δ[B] = (ρ_ B).inv ≫ B ◁ (η[B] ≫ Δ[B]) ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
  calc Δ[B] = (ρ_ B).inv ≫ (B ◁ η[B] ≫ μ[B]) ≫ Δ[B] := by rw [MonObj.mul_one, Iso.inv_hom_id_assoc]
    _ = (ρ_ B).inv ≫ B ◁ η[B] ≫ FrobeniusMonObj.right B := by
        rw [Category.assoc, ← FrobeniusMonObj.right_eq_mul_comp_comul]
    _ = _ := by rw [FrobeniusMonObj.right_def, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Left Frobenius expansion of multiplication. -/
theorem mul_eq_left_frobenius (B : C) [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] :
    μ[B] = Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ (μ[B] ≫ ε[B]) ≫ (ρ_ B).hom := by
  calc μ[B] = (μ[B] ≫ Δ[B]) ≫ B ◁ ε[B] ≫ (ρ_ B).hom := by
        rw [Category.assoc, ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]
    _ = FrobeniusMonObj.left B ≫ B ◁ ε[B] ≫ (ρ_ B).hom := by
        rw [← FrobeniusMonObj.left_eq_mul_comp_comul]
    _ = _ := by
        rw [FrobeniusMonObj.left_def]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Right Frobenius expansion of multiplication. -/
theorem mul_eq_right_frobenius (B : C) [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] :
    μ[B] = B ◁ Δ[B] ≫ (α_ B B B).inv ≫ (μ[B] ≫ ε[B]) ▷ B ≫ (λ_ B).hom := by
  calc μ[B] = (μ[B] ≫ Δ[B]) ≫ ε[B] ▷ B ≫ (λ_ B).hom := by
        rw [Category.assoc, ComonObj.counit_comul_assoc, Iso.inv_hom_id, Category.comp_id]
    _ = FrobeniusMonObj.right B ≫ ε[B] ▷ B ≫ (λ_ B).hom := by
        rw [← FrobeniusMonObj.right_eq_mul_comp_comul]
    _ = _ := by rw [FrobeniusMonObj.right_def]; simp only [Category.assoc, comp_whiskerRight_assoc]

end FrobeniusExpansions

section BraidedAbramsKock

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **Braided Abrams--Kock Theorem (commutativity implies cocommutativity without ambient
symmetry).** In any braided monoidal category, if $B$ is a commutative Frobenius monoid object
whose Frobenius coevaluation $\Delta_B \circ \eta_B$ is invariant under $\beta_{B,B}$, then $B$
is a cocommutative comonoid object. -/
theorem isCommComonObj_of_braided_commFrobenius (B : C) [MonObj B] [ComonObj B]
    [IsFrobeniusMonObj B] [IsCommMonObj B]
    (hcopair : η[B] ≫ Δ[B] ≫ (β_ B B).hom = η[B] ≫ Δ[B]) : IsCommComonObj B where
  comul_comm := by
    have hhexL : (α_ B B B).hom ≫ B ◁ (β_ B B).hom ≫ (α_ B B B).inv ≫ (β_ B B).hom ▷ B =
        (β_ (B ⊗ B) B).hom ≫ (α_ B B B).inv := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc Δ[B] ≫ (β_ B B).hom
        = (λ_ B).inv ≫ (η[B] ≫ Δ[B]) ▷ B ≫ (α_ B B B).hom ≫ (B ◁ μ[B] ≫ (β_ B B).hom) := by
            nth_rw 1 [comul_eq_left_frobenius B]; simp only [Category.assoc]
      _ = (λ_ B).inv ≫ (η[B] ≫ Δ[B]) ▷ B ≫ ((α_ B B B).hom ≫ (β_ B (B ⊗ B)).hom) ≫ μ[B] ▷ B := by
            rw [BraidedCategory.braiding_naturality_right]; simp only [Category.assoc]
      _ = (λ_ B).inv ≫ ((η[B] ≫ Δ[B]) ▷ B ≫ (β_ B B).hom ▷ B) ≫
            (α_ B B B).hom ≫ B ◁ (β_ B B).hom ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
            rw [BraidedCategory.braiding_tensor_right_hom]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (λ_ B).inv ≫ (η[B] ≫ Δ[B]) ▷ B ≫ (α_ B B B).hom ≫ B ◁ (β_ B B).hom ≫
            (α_ B B B).inv ≫ ((β_ B B).hom ≫ μ[B]) ▷ B := by
            rw [← comp_whiskerRight, Category.assoc, hcopair, IsCommMonObj.mul_comm]
      _ = (λ_ B).inv ≫ ((η[B] ≫ Δ[B]) ▷ B ≫ (β_ (B ⊗ B) B).hom) ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
            simp only [comp_whiskerRight, Category.assoc, reassoc_of% hhexL]
      _ = ((λ_ B).inv ≫ (β_ (𝟙_ C) B).hom) ≫ B ◁ (η[B] ≫ Δ[B]) ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
            rw [BraidedCategory.braiding_naturality_left]; simp only [Category.assoc]
      _ = (ρ_ B).inv ≫ B ◁ (η[B] ≫ Δ[B]) ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
            rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc]
      _ = Δ[B] := (comul_eq_right_frobenius B).symm

/-- Cocommutativity in a braided monoidal category implies invariance of comultiplication under
the inverse braiding $\beta_{B,B}^{-1}$. -/
@[reassoc]
theorem comul_braiding_inv (B : C) [ComonObj B] [IsCommComonObj B] :
    Δ[B] ≫ (β_ B B).inv = Δ[B] := by
  nth_rw 1 [← IsCommComonObj.comul_comm B]; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Dual Braided Abrams--Kock Theorem.** In any braided monoidal category, every cocommutative
symmetric Frobenius monoid object is a commutative monoid object. -/
theorem isCommMonObj_of_braided_cocommFrobenius (B : C) [MonObj B] [ComonObj B]
    [IsSymmetricFrobeniusMonObj B] [IsCommComonObj B] : IsCommMonObj B where
  mul_comm := by
    have hhexR : (β_ B B).hom ▷ B ≫ (α_ B B B).hom ≫ B ◁ (β_ B B).hom ≫ (α_ B B B).inv =
        (α_ B B B).hom ≫ (β_ B (B ⊗ B)).hom := by
      rw [BraidedCategory.braiding_tensor_right_hom]; simp only [Iso.hom_inv_id_assoc]
    calc (β_ B B).hom ≫ μ[B]
        = ((β_ B B).hom ≫ B ◁ Δ[B]) ≫ (α_ B B B).inv ≫ (μ[B] ≫ ε[B]) ▷ B ≫ (λ_ B).hom := by
            nth_rw 1 [mul_eq_right_frobenius B]; simp only [Category.assoc]
      _ = Δ[B] ▷ B ≫ ((β_ (B ⊗ B) B).hom ≫ (α_ B B B).inv) ≫ (μ[B] ≫ ε[B]) ▷ B ≫ (λ_ B).hom := by
            rw [← BraidedCategory.braiding_naturality_left]; simp only [Category.assoc]
      _ = Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ (β_ B B).hom ≫ (α_ B B B).inv ≫
            ((β_ B B).hom ▷ B ≫ (μ[B] ≫ ε[B]) ▷ B) ≫ (λ_ B).hom := by
            rw [BraidedCategory.braiding_tensor_left_hom]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (Δ[B] ≫ (β_ B B).hom) ▷ B ≫ (α_ B B B).hom ≫ B ◁ (β_ B B).hom ≫
            (α_ B B B).inv ≫ (μ[B] ≫ ε[B]) ▷ B ≫ (λ_ B).hom := by
            rw [← comp_whiskerRight, IsSymmetricFrobeniusMonObj.braiding_mul_counit,
              IsCommComonObj.comul_comm]
      _ = Δ[B] ▷ B ≫ (α_ B B B).hom ≫ ((β_ B (B ⊗ B)).hom ≫ (μ[B] ≫ ε[B]) ▷ B) ≫ (λ_ B).hom := by
            simp only [comp_whiskerRight, Category.assoc, reassoc_of% hhexR]
      _ = Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ (μ[B] ≫ ε[B]) ≫ ((β_ B (𝟙_ C)).hom ≫ (λ_ B).hom) := by
            rw [← BraidedCategory.braiding_naturality_right]; simp only [Category.assoc]
      _ = Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ (μ[B] ≫ ε[B]) ≫ (ρ_ B).hom := by
            rw [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = μ[B] := (mul_eq_left_frobenius B).symm

end BraidedAbramsKock

/-! ### 2. The Convolution Algebra `FrobConvEnd B` -/

section FrobConvEndCarrier

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Wrapper equipping `B ⟶ B` with the convolution product
$f * g = \mu_B \circ (f \otimes g) \circ \Delta_B$ and unit $1 = \eta_B \circ \varepsilon_B$. -/
@[ext]
structure FrobConvEnd (B : C) [MonObj B] [ComonObj B] where
  /-- The underlying categorical endomorphism $B \to B$. -/
  hom : B ⟶ B

namespace FrobConvEnd

variable {B : C} [MonObj B] [ComonObj B]

/-- Wrap an endomorphism `f : B ⟶ B` as an element of `FrobConvEnd B`. -/
@[expose] def of (f : B ⟶ B) : FrobConvEnd B := ⟨f⟩

@[simp, grind =] theorem hom_of (f : B ⟶ B) : (of f).hom = f := rfl

@[simp, grind =] theorem of_hom (f : FrobConvEnd B) : of f.hom = f := rfl

/-- Convolution multiplication $(f * g).\mathrm{hom} = \Delta_B \gg (f \otimes g) \gg \mu_B$. -/
instance instMul : Mul (FrobConvEnd B) where mul f g := ⟨Δ[B] ≫ (f.hom ⊗ₘ g.hom) ≫ μ[B]⟩

@[simp, grind =]
theorem mul_hom (f g : FrobConvEnd B) : (f * g).hom = Δ[B] ≫ (f.hom ⊗ₘ g.hom) ≫ μ[B] := rfl

/-- Convolution multiplicative identity `1 = ⟨ε[B] ≫ η[B]⟩`. -/
instance instOne : One (FrobConvEnd B) where one := ⟨ε[B] ≫ η[B]⟩

@[simp, grind =] theorem one_hom : (1 : FrobConvEnd B).hom = ε[B] ≫ η[B] := rfl

section Preadditive

variable [Preadditive C]

/-- Pointwise additive commutative group structure on `FrobConvEnd B`. -/
instance instAddCommGroup : AddCommGroup (FrobConvEnd B) :=
  (Equiv.mk FrobConvEnd.hom FrobConvEnd.of (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

@[simp, grind =] theorem zero_hom : (0 : FrobConvEnd B).hom = 0 := rfl

@[simp, grind =] theorem add_hom (f g : FrobConvEnd B) : (f + g).hom = f.hom + g.hom := rfl

@[simp, grind =] theorem neg_hom (f : FrobConvEnd B) : (-f).hom = -f.hom := rfl

@[simp, grind =] theorem sub_hom (f g : FrobConvEnd B) : (f - g).hom = f.hom - g.hom := rfl

@[simp, grind =] theorem nsmul_hom (n : ℕ) (f : FrobConvEnd B) : (n • f).hom = n • f.hom := rfl

@[simp, grind =] theorem zsmul_hom (z : ℤ) (f : FrobConvEnd B) : (z • f).hom = z • f.hom := rfl

@[simp, grind =]
theorem sum_hom {ι : Type*} (s : Finset ι) (f : ι → FrobConvEnd B) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

end Preadditive

section Ring

variable [Preadditive C] [MonoidalPreadditive C]

/-- Associative unital ring structure on `FrobConvEnd B` in any preadditive monoidal category. -/
instance instRing : Ring (FrobConvEnd B) where
  __ := (inferInstance : AddCommGroup (FrobConvEnd B))
  __ := (inferInstance : Mul (FrobConvEnd B))
  __ := (inferInstance : One (FrobConvEnd B))
  mul_assoc f g h := by
    ext
    change Δ[B] ≫ ((Δ[B] ≫ (f.hom ⊗ₘ g.hom) ≫ μ[B]) ⊗ₘ h.hom) ≫ μ[B] =
      Δ[B] ≫ (f.hom ⊗ₘ (Δ[B] ≫ (g.hom ⊗ₘ h.hom) ≫ μ[B])) ≫ μ[B]
    have hL : (Δ[B] ≫ (f.hom ⊗ₘ g.hom) ≫ μ[B]) ⊗ₘ h.hom =
        Δ[B] ▷ B ≫ ((f.hom ⊗ₘ g.hom) ⊗ₘ h.hom) ≫ μ[B] ▷ B := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    have hR : f.hom ⊗ₘ (Δ[B] ≫ (g.hom ⊗ₘ h.hom) ≫ μ[B]) =
        B ◁ Δ[B] ≫ (f.hom ⊗ₘ (g.hom ⊗ₘ h.hom)) ≫ B ◁ μ[B] := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    calc Δ[B] ≫ ((Δ[B] ≫ (f.hom ⊗ₘ g.hom) ≫ μ[B]) ⊗ₘ h.hom) ≫ μ[B]
        = (Δ[B] ≫ Δ[B] ▷ B ≫ (α_ B B B).hom) ≫ (α_ B B B).inv ≫
            (((f.hom ⊗ₘ g.hom) ⊗ₘ h.hom) ≫ (α_ B B B).hom) ≫ B ◁ μ[B] ≫ μ[B] := by
            rw [hL]; simp only [Category.assoc, MonObj.mul_assoc, Iso.hom_inv_id_assoc]
      _ = Δ[B] ≫ B ◁ Δ[B] ≫ (f.hom ⊗ₘ (g.hom ⊗ₘ h.hom)) ≫ B ◁ μ[B] ≫ μ[B] := by
            rw [← ComonObj.comul_assoc, associator_naturality]; simp [Category.assoc]
      _ = _ := by rw [hR]; simp only [Category.assoc]
  one_mul f := by
    ext; change Δ[B] ≫ ((ε[B] ≫ η[B]) ⊗ₘ f.hom) ≫ μ[B] = f.hom
    calc Δ[B] ≫ ((ε[B] ≫ η[B]) ⊗ₘ f.hom) ≫ μ[B]
        = (Δ[B] ≫ ε[B] ▷ B) ≫ 𝟙_ C ◁ f.hom ≫ (η[B] ▷ B ≫ μ[B]) := by
            rw [tensorHom_def_assoc, comp_whiskerRight_assoc, ← whisker_exchange_assoc]
            simp only [Category.assoc]
      _ = f.hom := by
            rw [ComonObj.counit_comul, MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  mul_one f := by
    ext; change Δ[B] ≫ (f.hom ⊗ₘ (ε[B] ≫ η[B])) ≫ μ[B] = f.hom
    calc Δ[B] ≫ (f.hom ⊗ₘ (ε[B] ≫ η[B])) ≫ μ[B]
        = (Δ[B] ≫ B ◁ ε[B]) ≫ f.hom ▷ 𝟙_ C ≫ (B ◁ η[B] ≫ μ[B]) := by
            rw [tensorHom_def'_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
              whisker_exchange_assoc]; simp only [Category.assoc]
      _ = f.hom := by
            rw [ComonObj.comul_counit, MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  zero_mul _ := by ext; simp [tensorHom_def]
  mul_zero _ := by ext; simp [tensorHom_def]
  left_distrib _ _ _ := by ext; simp [tensorHom_def]
  right_distrib _ _ _ := by ext; simp [tensorHom_def]

/-- Commutative ring structure on `FrobConvEnd B` in any braided preadditive monoidal category
when $B$ is both commutative and cocommutative (no symmetry of the braiding is needed). -/
instance instCommRing [BraidedCategory C] [IsCommMonObj B] [IsCommComonObj B] :
    CommRing (FrobConvEnd B) where
  __ := (inferInstance : Ring (FrobConvEnd B))
  mul_comm f g := by
    ext; change Δ[B] ≫ (f.hom ⊗ₘ g.hom) ≫ μ[B] = Δ[B] ≫ (g.hom ⊗ₘ f.hom) ≫ μ[B]
    calc Δ[B] ≫ (f.hom ⊗ₘ g.hom) ≫ μ[B]
        = Δ[B] ≫ (f.hom ⊗ₘ g.hom) ≫ (β_ B B).hom ≫ μ[B] := by rw [IsCommMonObj.mul_comm]
      _ = (Δ[B] ≫ (β_ B B).hom) ≫ (g.hom ⊗ₘ f.hom) ≫ μ[B] := by
            rw [BraidedCategory.braiding_naturality_assoc, Category.assoc]
      _ = _ := by rw [IsCommComonObj.comul_comm]

end Ring

section ModuleAndAlgebra

variable {k : Type w} [Preadditive C]

/-- Pointwise `k`-module structure on `FrobConvEnd B` in any `k`-linear category. -/
instance instModule [Semiring k] [Linear k C] : Module k (FrobConvEnd B) :=
  { smul := fun r f ↦ ⟨r • f.hom⟩, one_smul := fun _ ↦ by ext; exact one_smul _ _,
    mul_smul := fun _ _ _ ↦ by ext; exact mul_smul _ _ _,
    smul_zero := fun _ ↦ by ext; exact smul_zero _,
    smul_add := fun _ _ _ ↦ by ext; exact smul_add _ _ _,
    add_smul := fun _ _ _ ↦ by ext; exact add_smul _ _ _,
    zero_smul := fun _ ↦ by ext; exact zero_smul _ _ }

@[simp, grind =] theorem smul_hom [Semiring k] [Linear k C] (r : k) (f : FrobConvEnd B) :
    (r • f).hom = r • f.hom := rfl

/-- Canonical `k`-linear equivalence `FrobConvEnd B ≃ₗ[k] (B ⟶ B)`. -/
@[expose]
def homLinearEquiv (k : Type w) [Semiring k] [Linear k C] : FrobConvEnd B ≃ₗ[k] (B ⟶ B) :=
  { toFun := FrobConvEnd.hom, invFun := FrobConvEnd.of, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem homLinearEquiv_apply [Semiring k] [Linear k C] (f : FrobConvEnd B) :
    homLinearEquiv k f = f.hom := rfl

@[simp, grind =] theorem homLinearEquiv_symm_apply [Semiring k] [Linear k C] (f : B ⟶ B) :
    (homLinearEquiv k).symm f = of f := rfl

/-- Associative unital `k`-algebra structure on `FrobConvEnd B` in any `k`-linear monoidal
category, with `algebraMap k (FrobConvEnd B) r = ⟨r • (ε[B] ≫ η[B])⟩`. -/
instance instAlgebra [CommSemiring k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    Algebra k (FrobConvEnd B) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext; simp [tensorHom_def])
    (fun _ _ _ ↦ by ext; simp [tensorHom_def])

@[simp, grind =]
theorem algebraMap_hom [CommSemiring k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (r : k) : (algebraMap k (FrobConvEnd B) r).hom = r • (ε[B] ≫ η[B]) := by
  rw [Algebra.algebraMap_eq_smul_one, smul_hom, one_hom]

end ModuleAndAlgebra

end FrobConvEnd

end FrobConvEndCarrier

/-! ### 3. Frobenius Trace, Pairing, Transpose, and Circle Trace -/

section TraceAndTranspose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The Frobenius transpose $g^\dagger : B \to B$ of an endomorphism $g : B \to B$, defined as the
right adjoint mate of $g$ with respect to `exactPairingOfIsFrobeniusMonObj B`. -/
@[expose]
def frobTranspose {B : C} [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] (g : B ⟶ B) : B ⟶ B :=
  ExactPairing.rightMate (exactPairingOfIsFrobeniusMonObj B) (exactPairingOfIsFrobeniusMonObj B) g

/-- Definitional unfolding of `frobTranspose`. -/
theorem frobTranspose_def {B : C} [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] (g : B ⟶ B) :
    frobTranspose g = ExactPairing.rightMate
      (exactPairingOfIsFrobeniusMonObj B) (exactPairingOfIsFrobeniusMonObj B) g := rfl

@[simp, grind =]
theorem frobTranspose_id (B : C) [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] :
    frobTranspose (𝟙 B) = 𝟙 B := ExactPairing.rightMate_id (exactPairingOfIsFrobeniusMonObj B)

/-- The Frobenius transpose reverses composition of endomorphisms. -/
theorem frobTranspose_comp {B : C} [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] (f g : B ⟶ B) :
    frobTranspose (f ≫ g) = frobTranspose g ≫ frobTranspose f :=
  ExactPairing.comp_rightMate (exactPairingOfIsFrobeniusMonObj B)
    (exactPairingOfIsFrobeniusMonObj B) (exactPairingOfIsFrobeniusMonObj B) f g

/-- Moving the second tensor factor to the first via the Frobenius transpose inside the
convolution pairing loop. -/
theorem one_comul_tensorHom_mul_counit_eq_frobTranspose {B : C} [MonObj B] [ComonObj B]
    [IsFrobeniusMonObj B] (f g : B ⟶ B) :
    η[B] ≫ Δ[B] ≫ (f ⊗ₘ g) ≫ μ[B] ≫ ε[B] =
      η[B] ≫ Δ[B] ≫ (f ≫ frobTranspose g) ▷ B ≫ μ[B] ≫ ε[B] := by
  let p := exactPairingOfIsFrobeniusMonObj B
  have hmate : frobTranspose g ▷ B ≫ μ[B] ≫ ε[B] = B ◁ g ≫ μ[B] ≫ ε[B] :=
    ExactPairing.rightMate_comp_evaluation p p g
  rw [tensorHom_def_assoc, ← hmate, ← comp_whiskerRight_assoc]

section TransposeLinear

variable [Preadditive C] [MonoidalPreadditive C]

@[simp, grind =]
theorem frobTranspose_zero (B : C) [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] :
    frobTranspose (0 : B ⟶ B) = 0 := by
  let _ : ExactPairing B B := exactPairingOfIsFrobeniusMonObj B
  apply ExactPairing.rightHom_ext (X := B) (Y := B)
  rw [frobTranspose_def, ExactPairing.rightMate_comp_evaluation]; simp

@[simp, grind =]
theorem frobTranspose_add {B : C} [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] (f g : B ⟶ B) :
    frobTranspose (f + g) = frobTranspose f + frobTranspose g := by
  let _ : ExactPairing B B := exactPairingOfIsFrobeniusMonObj B
  apply ExactPairing.rightHom_ext (X := B) (Y := B)
  simp only [frobTranspose_def, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    ExactPairing.rightMate_comp_evaluation]

@[simp, grind =]
theorem frobTranspose_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {B : C} [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] (r : k) (f : B ⟶ B) :
    frobTranspose (r • f) = r • frobTranspose f := by
  let _ : ExactPairing B B := exactPairingOfIsFrobeniusMonObj B
  apply ExactPairing.rightHom_ext (X := B) (Y := B)
  simp only [frobTranspose_def, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, ExactPairing.rightMate_comp_evaluation]

end TransposeLinear

section TransposeBraided

variable [BraidedCategory C]

/-- For a symmetric Frobenius monoid object $B$ in any braided monoidal category, the right
Frobenius transpose coincides with the left adjoint mate of the Frobenius self-duality pairing. -/
theorem frobTranspose_eq_leftMate (B : C) [MonObj B] [ComonObj B]
    [IsSymmetricFrobeniusMonObj B] (g : B ⟶ B) :
    frobTranspose g = ExactPairing.leftMate
      (exactPairingOfIsFrobeniusMonObj B) (exactPairingOfIsFrobeniusMonObj B) g := by
  let p : ExactPairing B B := exactPairingOfIsFrobeniusMonObj B
  let _ : ExactPairing B B := p
  apply ExactPairing.rightHom_ext (X := B) (Y := B)
  rw [frobTranspose_def, ExactPairing.rightMate_comp_evaluation]
  have hev : (β_ B B).hom ≫ ε_ B B = ε_ B B := IsSymmetricFrobeniusMonObj.braiding_mul_counit
  calc B ◁ g ≫ ε_ B B = B ◁ g ≫ (β_ B B).hom ≫ ε_ B B := by rw [hev]
    _ = (β_ B B).hom ≫ g ▷ B ≫ ε_ B B := by rw [BraidedCategory.braiding_naturality_right_assoc]
    _ = (β_ B B).hom ≫ B ◁ (ExactPairing.leftMate p p g) ≫ ε_ B B := by
          rw [← ExactPairing.leftMate_comp_evaluation p p g]
    _ = (ExactPairing.leftMate p p g) ▷ B ≫ ε_ B B := by
          rw [← BraidedCategory.braiding_naturality_left_assoc, hev]

/-- For any symmetric (in particular, commutative) Frobenius monoid object $B$ in a braided
monoidal category, the Frobenius transpose is an involution: $(g^\dagger)^\dagger = g$. -/
@[simp, grind =]
theorem frobTranspose_frobTranspose (B : C) [MonObj B] [ComonObj B]
    [IsSymmetricFrobeniusMonObj B] (g : B ⟶ B) :
    frobTranspose (frobTranspose g) = g := by
  let p : ExactPairing B B := exactPairingOfIsFrobeniusMonObj B
  let _ : ExactPairing B B := p
  rw [frobTranspose_eq_leftMate B (frobTranspose g)]
  apply ExactPairing.leftHom_ext (X := B) (Y := B)
  rw [ExactPairing.coevaluation_comp_leftMate p p (frobTranspose g), frobTranspose_def,
    ExactPairing.coevaluation_comp_rightMate p p g]

end TransposeBraided

section TraceDefs

variable {k : Type w} [CommSemiring k] [Preadditive C] [Linear k C]

/-- The canonical convolution trace functional $\tau(f) = e_{\mathbf{1}}(\varepsilon_B \circ f
\circ \eta_B)$ on `FrobConvEnd B`. -/
@[expose]
def convTrace {B : C} [MonObj B] [ComonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k) :
    FrobConvEnd B →ₗ[k] k where
  toFun f := eUnit (End.of (η[B] ≫ f.hom ≫ ε[B]))
  map_add' _ _ := by simp [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' _ _ := by simp [Linear.smul_comp, Linear.comp_smul]

@[simp, grind =]
theorem convTrace_apply {B : C} [MonObj B] [ComonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k)
    (f : FrobConvEnd B) : convTrace eUnit f = eUnit (End.of (η[B] ≫ f.hom ≫ ε[B])) := rfl

/-- Evaluating `convTrace eUnit` on `FrobConvEnd.of f`. -/
theorem convTrace_of {B : C} [MonObj B] [ComonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k) (f : B ⟶ B) :
    convTrace eUnit (FrobConvEnd.of f) = eUnit (End.of (η[B] ≫ f ≫ ε[B])) := rfl

/-- The convolution pairing $\langle f, g \rangle = \tau(f * g)$ on `FrobConvEnd B`. -/
@[expose]
def convPairing {B : C} [MonObj B] [ComonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k)
    (f g : FrobConvEnd B) : k := convTrace eUnit (f * g)

/-- Definitional unfolding of `convPairing`. -/
theorem convPairing_def {B : C} [MonObj B] [ComonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k)
    (f g : FrobConvEnd B) : convPairing eUnit f g = convTrace eUnit (f * g) := rfl

/-- Explicit monoidal loop expansion of `convPairing`. -/
theorem convPairing_eq {B : C} [MonObj B] [ComonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k)
    (f g : FrobConvEnd B) :
    convPairing eUnit f g =
      eUnit (End.of (η[B] ≫ Δ[B] ≫ (f.hom ⊗ₘ g.hom) ≫ μ[B] ≫ ε[B])) := by
  simp only [convPairing_def, convTrace_apply, FrobConvEnd.mul_hom, Category.assoc]

/-- Associativity of the convolution pairing. -/
theorem convPairing_mul_assoc [MonoidalPreadditive C] {B : C} [MonObj B] [ComonObj B]
    (eUnit : End (𝟙_ C) ≃ₐ[k] k) (f g h : FrobConvEnd B) :
    convPairing eUnit (f * g) h = convPairing eUnit f (g * h) := by
  rw [convPairing_def, convPairing_def, mul_assoc]

/-- Symmetry of the convolution pairing when $B$ is commutative and cocommutative in a braided
monoidal category. -/
theorem convPairing_comm [MonoidalPreadditive C] [BraidedCategory C] {B : C} [MonObj B]
    [ComonObj B] [IsCommMonObj B] [IsCommComonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k)
    (f g : FrobConvEnd B) : convPairing eUnit f g = convPairing eUnit g f := by
  rw [convPairing_def, convPairing_def, mul_comm]

/-- Identification of the convolution pairing with the local Atiyah--Segal circle trace of
$f \gg g^\dagger$ for any symmetric Frobenius monoid object $B$ in a braided category. -/
theorem convPairing_eq_circleTrace [BraidedCategory C] (B : C) [MonObj B] [ComonObj B]
    [IsSymmetricFrobeniusMonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k) (f g : FrobConvEnd B) :
    convPairing eUnit f g = eUnit (End.of (ExactPairing.circleTrace
      (exactPairingOfIsFrobeniusMonObj B) (f.hom ≫ frobTranspose g.hom))) := by
  rw [convPairing_eq, one_comul_tensorHom_mul_counit_eq_frobTranspose,
    circleTrace_of_isSymmetricFrobeniusMonObj]

/-- If the Frobenius trace form on $B \to B$ is nondegenerate on both sides, then
`convTrace eUnit` is a Frobenius functional on `FrobConvEnd B`. -/
theorem isFrobeniusFunctional_convTrace [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] (B : C) [MonObj B] [ComonObj B] [IsSymmetricFrobeniusMonObj B]
    (eUnit : End (𝟙_ C) ≃ₐ[k] k)
    (hLeft : ∀ f : B ⟶ B,
      (∀ h : B ⟶ B, eUnit (End.of (η[B] ≫ Δ[B] ≫ (f ≫ h) ▷ B ≫ μ[B] ≫ ε[B])) = 0) → f = 0)
    (hRight : ∀ h : B ⟶ B,
      (∀ f : B ⟶ B, eUnit (End.of (η[B] ≫ Δ[B] ≫ (f ≫ h) ▷ B ≫ μ[B] ≫ ε[B])) = 0) → h = 0) :
    (convTrace (B := B) eUnit).IsFrobeniusFunctional := by
  refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun f hf ↦ ?_, fun g hg ↦ ?_⟩
  · ext; refine hLeft f.hom fun h ↦ ?_
    simpa only [← convPairing_def, convPairing_eq, one_comul_tensorHom_mul_counit_eq_frobTranspose,
      FrobConvEnd.hom_of, frobTranspose_frobTranspose] using hf (FrobConvEnd.of (frobTranspose h))
  · have htr : frobTranspose g.hom = 0 := hRight _ fun f ↦ by
      simpa only [← convPairing_def, convPairing_eq, FrobConvEnd.hom_of,
        one_comul_tensorHom_mul_counit_eq_frobTranspose] using hg (FrobConvEnd.of f)
    ext; rw [FrobConvEnd.zero_hom, ← frobTranspose_frobTranspose B g.hom, htr, frobTranspose_zero]

/-- In a braided monoidal category, if $B$ is a commutative and cocommutative Frobenius monoid
object whose Frobenius trace form is left-nondegenerate, then `convTrace eUnit` is a symmetric
Frobenius functional on `FrobConvEnd B`. -/
theorem isSymmetricFrobeniusFunctional_convTrace [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] {B : C} [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] [IsCommMonObj B]
    [IsCommComonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k)
    (hLeft : ∀ f : B ⟶ B,
      (∀ h : B ⟶ B, eUnit (End.of (η[B] ≫ Δ[B] ≫ (f ≫ h) ▷ B ≫ μ[B] ≫ ε[B])) = 0) → f = 0) :
    (convTrace (B := B) eUnit).IsSymmetricFrobeniusFunctional := by
  let _ : IsCommFrobeniusMonObj B := { toIsCommMonObj := inferInstance }
  have hcomm : ∀ f g : FrobConvEnd B, convTrace eUnit (f * g) = convTrace eUnit (g * f) :=
    fun f g ↦ congrArg (convTrace eUnit) (mul_comm f g)
  have hvan : ∀ f : FrobConvEnd B, (∀ g, convTrace eUnit (f * g) = 0) → f = 0 := fun f hf ↦ by
    ext; refine hLeft f.hom fun h ↦ ?_
    simpa only [← convPairing_def, convPairing_eq, one_comul_tensorHom_mul_counit_eq_frobTranspose,
      FrobConvEnd.hom_of, frobTranspose_frobTranspose] using hf (FrobConvEnd.of (frobTranspose h))
  exact ⟨LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨hvan, fun g hg ↦ hvan g fun f ↦ (hcomm g f).trans (hg f)⟩, hcomm⟩

end TraceDefs

section TraceSimple

variable [Preadditive C]

/-- Specialization of `convTrace` using Schur's lemma `TauCeti.endAlgEquivOfSimple k (𝟙_ C)` when
the monoidal unit is simple with finite-dimensional endomorphisms over an algebraically closed
field $k$. -/
noncomputable def convTraceSimple (k : Type w) [Field k] [IsAlgClosed k] [Linear k C]
    [Limits.HasKernels C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
    {B : C} [MonObj B] [ComonObj B] : FrobConvEnd B →ₗ[k] k :=
  convTrace (TauCeti.endAlgEquivOfSimple k (𝟙_ C))

/-- Evaluation of `convTraceSimple` via Schur's lemma. -/
theorem convTraceSimple_apply (k : Type w) [Field k] [IsAlgClosed k] [Linear k C]
    [Limits.HasKernels C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
    {B : C} [MonObj B] [ComonObj B] (f : FrobConvEnd B) :
    convTraceSimple k f = convTrace (TauCeti.endAlgEquivOfSimple k (𝟙_ C)) f := by
  dsimp only [convTraceSimple]

end TraceSimple

end TraceAndTranspose

/-! ### 4. Multiplicity-Free Biproduct Basis, Structure Constants, and Nondegeneracy -/

section EndScalarHelper

variable {k : Type w} [CommSemiring k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Any endomorphism of an object $X$ with $e : \mathrm{End}(X) \xrightarrow{\sim} k$ is the
scalar multiple $e(\mathrm{End.of}\, f) \cdot \mathrm{id}_X$. -/
theorem end_eq_smul_id_of_algEquiv {X : C} (e : End X ≃ₐ[k] k) (f : X ⟶ X) :
    f = e (End.of f) • 𝟙 X := by
  have hsymm : e.symm (e (End.of f)) = algebraMap k (End X) (e (End.of f)) := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using e.symm.commutes (e (End.of f))
  rw [e.symm_apply_apply] at hsymm
  simpa only [End.algebraMap_asHom] using congrArg End.asHom hsymm

end EndScalarHelper

section BiproductProjDef

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Summand projector `⟨π i ≫ ι i⟩ : FrobConvEnd B` associated to a biproduct decomposition. -/
@[expose]
def biproductProj {I : Type*} {B : C} [MonObj B] [ComonObj B] {X : I → C}
    (ι : ∀ i, X i ⟶ B) (π : ∀ i, B ⟶ X i) (i : I) : FrobConvEnd B := FrobConvEnd.of (π i ≫ ι i)

@[simp, grind =]
theorem biproductProj_hom {I : Type*} {B : C} [MonObj B] [ComonObj B] {X : I → C}
    (ι : ∀ i, X i ⟶ B) (π : ∀ i, B ⟶ X i) (i : I) : (biproductProj ι π i).hom = π i ≫ ι i := rfl

end BiproductProjDef

section MultiplicityFreeBiproduct

variable {k : Type w} [CommSemiring k]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]

omit [MonoidalCategory C] in
/-- Expansion of any $f : B \to B$ along a finite multiplicity-free biproduct decomposition into
pairwise orthogonal simple-like summands. -/
theorem hom_eq_sum_biproductProj {I : Type*} [Fintype I] {B : C} {X : I → C}
    (ι : ∀ i, X i ⟶ B) (π : ∀ i, B ⟶ X i) (htotal : ∑ i : I, π i ≫ ι i = 𝟙 B)
    (eX : ∀ i, End (X i) ≃ₐ[k] k) (hzero : ∀ i j, i ≠ j → Subsingleton (X i ⟶ X j)) (f : B ⟶ B) :
    f = ∑ i : I, eX i (End.of (ι i ≫ f ≫ π i)) • (π i ≫ ι i) := by
  classical
  calc f = ((∑ i : I, π i ≫ ι i) ≫ f) ≫ ∑ j : I, π j ≫ ι j := by rw [htotal]; simp
    _ = ∑ i : I, ∑ j : I, π i ≫ (ι i ≫ f ≫ π j) ≫ ι j := by
        rw [Preadditive.sum_comp, Preadditive.sum_comp]
        simp only [Preadditive.comp_sum, Category.assoc]
    _ = ∑ i : I, π i ≫ (ι i ≫ f ≫ π i) ≫ ι i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          rw [(hzero i j hji.symm).elim (ι i ≫ f ≫ π j) 0, Limits.zero_comp, Limits.comp_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = ∑ i : I, eX i (End.of (ι i ≫ f ≫ π i)) • (π i ≫ ι i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [end_eq_smul_id_of_algEquiv (eX i) (ι i ≫ f ≫ π i)]
        simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp]

section BiproductEquiv

variable {I : Type*} [Fintype I] {B : C} [MonObj B] [ComonObj B] {X : I → C}
variable (ι : ∀ i, X i ⟶ B) (π : ∀ i, B ⟶ X i)
variable (hιπ_self : ∀ i, ι i ≫ π i = 𝟙 (X i)) (hιπ_ne : ∀ i j, i ≠ j → ι i ≫ π j = 0)
variable (htotal : ∑ i : I, π i ≫ ι i = 𝟙 B)
variable (eX : ∀ i, End (X i) ≃ₐ[k] k) (hzero : ∀ i j, i ≠ j → Subsingleton (X i ⟶ X j))

/-- Explicit `k`-linear isomorphism `FrobConvEnd B ≃ₗ[k] (I → k)` showing that `biproductProj`
forms a $k$-basis of `FrobConvEnd B`. -/
@[expose]
def frobConvEndEquivPi : FrobConvEnd B ≃ₗ[k] (I → k) where
  toFun f i := eX i (End.of (ι i ≫ f.hom ≫ π i))
  invFun a := ∑ i : I, a i • biproductProj ι π i
  map_add' _ _ := by ext i; simp [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' _ _ := by ext i; simp [Linear.smul_comp, Linear.comp_smul]
  left_inv f := by
    ext; simp only [FrobConvEnd.sum_hom, FrobConvEnd.smul_hom, biproductProj_hom]
    exact (hom_eq_sum_biproductProj ι π htotal eX hzero f.hom).symm
  right_inv a := by
    classical
    ext j
    simp only [FrobConvEnd.sum_hom, FrobConvEnd.smul_hom, biproductProj_hom,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
    rw [Finset.sum_eq_single j]
    · simp only [← Category.assoc, hιπ_self, Category.id_comp, End.of_smul, End.of_id, map_smul,
        map_one, smul_eq_mul, mul_one]
    · intro i _ hij; simp only [← Category.assoc, hιπ_ne j i hij.symm, Limits.zero_comp, smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp, grind =]
theorem frobConvEndEquivPi_apply (f : FrobConvEnd B) (i : I) :
    frobConvEndEquivPi ι π hιπ_self hιπ_ne htotal eX hzero f i =
      eX i (End.of (ι i ≫ f.hom ≫ π i)) := rfl

@[simp, grind =]
theorem frobConvEndEquivPi_symm_apply (a : I → k) :
    (frobConvEndEquivPi ι π hιπ_self hιπ_ne htotal eX hzero).symm a =
      ∑ i : I, a i • biproductProj ι π i := rfl

include hιπ_self hιπ_ne htotal eX hzero in
/-- Nondegeneracy of the Frobenius trace form on $B \to B$ for any finite multiplicity-free
biproduct decomposition whose summand Frobenius traces are units in $k$. -/
theorem frobTraceForm_nondegenerate_of_biproduct [MonoidalPreadditive C] [MonoidalLinear k C]
    (eUnit : End (𝟙_ C) ≃ₐ[k] k)
    (hunit : ∀ i : I,
      IsUnit (eUnit (End.of (η[B] ≫ Δ[B] ≫ (π i ≫ ι i) ▷ B ≫ μ[B] ≫ ε[B])))) :
    (∀ f : B ⟶ B,
      (∀ h : B ⟶ B, eUnit (End.of (η[B] ≫ Δ[B] ≫ (f ≫ h) ▷ B ≫ μ[B] ≫ ε[B])) = 0) → f = 0) ∧
    (∀ h : B ⟶ B,
      (∀ f : B ⟶ B, eUnit (End.of (η[B] ≫ Δ[B] ≫ (f ≫ h) ▷ B ≫ μ[B] ≫ ε[B])) = 0) → h = 0) := by
  classical
  have hvan : ∀ {f : B ⟶ B}, (∀ j, eUnit (End.of (η[B] ≫ Δ[B] ≫
      (eX j (End.of (ι j ≫ f ≫ π j)) • (π j ≫ ι j)) ▷ B ≫ μ[B] ≫ ε[B])) = 0) → f = 0 := by
    intro f hmul; rw [hom_eq_sum_biproductProj ι π htotal eX hzero f]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := hmul j
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
      End.of_smul, map_smul, smul_eq_mul] at hj
    rw [(hunit j).mul_left_eq_zero.mp hj, zero_smul]
  refine ⟨fun f hf ↦ hvan fun j ↦ ?_, fun h hh ↦ hvan fun j ↦ ?_⟩
  · have hR : f ≫ (π j ≫ ι j) = eX j (End.of (ι j ≫ f ≫ π j)) • (π j ≫ ι j) := by
      conv_lhs => rw [hom_eq_sum_biproductProj ι π htotal eX hzero f]
      simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
      rw [Finset.sum_eq_single j]
      · rw [reassoc_of% hιπ_self j]
      · intro i _ hij
        rw [reassoc_of% hιπ_ne i j hij, Limits.zero_comp, Limits.comp_zero, smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simpa only [hR] using hf (π j ≫ ι j)
  · have hL : (π j ≫ ι j) ≫ h = eX j (End.of (ι j ≫ h ≫ π j)) • (π j ≫ ι j) := by
      conv_lhs => rw [hom_eq_sum_biproductProj ι π htotal eX hzero h]
      simp only [Preadditive.comp_sum, Linear.comp_smul, Category.assoc]
      rw [Finset.sum_eq_single j]
      · rw [reassoc_of% hιπ_self j]
      · intro i _ hij
        rw [reassoc_of% hιπ_ne j i hij.symm, Limits.zero_comp, Limits.comp_zero, smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simpa only [hL] using hh (π j ≫ ι j)

include hιπ_self hιπ_ne htotal eX hzero in
/-- For a braided commutative and cocommutative Frobenius monoid object $B$ admitting a finite
multiplicity-free biproduct decomposition with invertible summand Frobenius traces,
`convTrace eUnit` is a symmetric Frobenius functional on `FrobConvEnd B`. -/
theorem isSymmetricFrobeniusFunctional_convTrace_of_biproduct [BraidedCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFrobeniusMonObj B] [IsCommMonObj B] [IsCommComonObj B] (eUnit : End (𝟙_ C) ≃ₐ[k] k)
    (hunit : ∀ i : I,
      IsUnit (eUnit (End.of (η[B] ≫ Δ[B] ≫ (π i ≫ ι i) ▷ B ≫ μ[B] ≫ ε[B])))) :
    (convTrace (B := B) eUnit).IsSymmetricFrobeniusFunctional :=
  isSymmetricFrobeniusFunctional_convTrace eUnit
    (frobTraceForm_nondegenerate_of_biproduct ι π hιπ_self hιπ_ne htotal eX hzero eUnit hunit).1

end BiproductEquiv

/-- Structure-constant multiplication formula for summand projectors in `FrobConvEnd B`. -/
theorem biproductProj_mul {I : Type*} [Fintype I] {B : C} [MonObj B] [ComonObj B] {X : I → C}
    (ι : ∀ i, X i ⟶ B) (π : ∀ i, B ⟶ X i) (htotal : ∑ i : I, π i ≫ ι i = 𝟙 B)
    (eX : ∀ i, End (X i) ≃ₐ[k] k) (hzero : ∀ i j, i ≠ j → Subsingleton (X i ⟶ X j)) (i j : I) :
    biproductProj ι π i * biproductProj ι π j =
      ∑ l : I,
        eX l (End.of (ι l ≫ Δ[B] ≫ ((π i ≫ ι i) ⊗ₘ (π j ≫ ι j)) ≫ μ[B] ≫ π l)) •
          biproductProj ι π l := by
  ext
  simp only [FrobConvEnd.mul_hom, FrobConvEnd.sum_hom, FrobConvEnd.smul_hom, biproductProj_hom]
  simpa only [Category.assoc] using
    hom_eq_sum_biproductProj ι π htotal eX hzero (Δ[B] ≫ ((π i ≫ ι i) ⊗ₘ (π j ≫ ι j)) ≫ μ[B])

/-- Evaluation of `convTrace` on a summand projector `biproductProj ι π i`. -/
theorem convTrace_biproductProj {I : Type*} {B : C} [MonObj B] [ComonObj B] {X : I → C}
    (ι : ∀ i, X i ⟶ B) (π : ∀ i, B ⟶ X i) (eUnit : End (𝟙_ C) ≃ₐ[k] k) (i : I) :
    convTrace eUnit (biproductProj ι π i) = eUnit (End.of (η[B] ≫ π i ≫ ι i ≫ ε[B])) := by
  simp only [convTrace_apply, biproductProj_hom, Category.assoc]

end MultiplicityFreeBiproduct

/-! ### 5. Simple-Current Graded Convolution Theorem -/

section SimpleCurrentGrading

variable {G : Type*} [Mul G]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- Automatic grading preservation of multiplication on a simple-current graded object. -/
theorem simpleCurrent_mul_comp_eq_zero {B : C} [MonObj B] {X : G → C}
    (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g)
    (hzero : ∀ g h, g ≠ h → Subsingleton (X g ⟶ X h))
    (hfusion : ∀ g h : G, Nonempty (X g ⊗ X h ≅ X (g * h))) {g h l : G} (hl : l ≠ g * h) :
    (ι g ⊗ₘ ι h) ≫ μ[B] ≫ π l = 0 := by
  obtain ⟨φ⟩ := hfusion g h
  have h0 : φ.inv ≫ (ι g ⊗ₘ ι h) ≫ μ[B] ≫ π l = 0 := (hzero (g * h) l hl.symm).elim _ _
  rw [← φ.hom_inv_id_assoc ((ι g ⊗ₘ ι h) ≫ μ[B] ≫ π l), h0, Limits.comp_zero]

/-- Automatic grading preservation of comultiplication on a simple-current graded object. -/
theorem simpleCurrent_comul_comp_eq_zero {B : C} [ComonObj B] {X : G → C}
    (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g)
    (hzero : ∀ g h, g ≠ h → Subsingleton (X g ⟶ X h))
    (hfusion : ∀ g h : G, Nonempty (X g ⊗ X h ≅ X (g * h))) {l g h : G} (hl : l ≠ g * h) :
    ι l ≫ Δ[B] ≫ (π g ⊗ₘ π h) = 0 := by
  obtain ⟨φ⟩ := hfusion g h
  have h0 : (ι l ≫ Δ[B] ≫ (π g ⊗ₘ π h)) ≫ φ.hom = 0 := (hzero l (g * h) hl).elim _ _
  rw [← Category.comp_id (ι l ≫ Δ[B] ≫ (π g ⊗ₘ π h)), ← φ.hom_inv_id, ← Category.assoc, h0,
    Limits.zero_comp]

private lemma simpleCurrent_mul_eq_comp [Fintype G] {B : C} [MonObj B] {X : G → C}
    (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g) (htotal : ∑ g : G, π g ≫ ι g = 𝟙 B)
    (hzero : ∀ g h, g ≠ h → Subsingleton (X g ⟶ X h))
    (hfusion : ∀ g h : G, Nonempty (X g ⊗ X h ≅ X (g * h))) (g h : G) :
    (ι g ⊗ₘ ι h) ≫ μ[B] = ((ι g ⊗ₘ ι h) ≫ μ[B] ≫ π (g * h)) ≫ ι (g * h) := by
  classical
  have h1 : (ι g ⊗ₘ ι h) ≫ μ[B] = ∑ l : G, ((ι g ⊗ₘ ι h) ≫ μ[B] ≫ π l) ≫ ι l := by
    conv_lhs => rw [← Category.comp_id ((ι g ⊗ₘ ι h) ≫ μ[B]), ← htotal]
    simp only [Preadditive.comp_sum, Category.assoc]
  conv_lhs => rw [h1]
  rw [Finset.sum_eq_single (g * h)]
  · intro l _ hl; rw [simpleCurrent_mul_comp_eq_zero ι π hzero hfusion hl, Limits.zero_comp]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma simpleCurrent_comul_eq_comp [Fintype G] {B : C} [ComonObj B] {X : G → C}
    (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g) (htotal : ∑ g : G, π g ≫ ι g = 𝟙 B)
    (hzero : ∀ g h, g ≠ h → Subsingleton (X g ⟶ X h))
    (hfusion : ∀ g h : G, Nonempty (X g ⊗ X h ≅ X (g * h))) (g h : G) :
    Δ[B] ≫ (π g ⊗ₘ π h) = π (g * h) ≫ (ι (g * h) ≫ Δ[B] ≫ (π g ⊗ₘ π h)) := by
  classical
  have h1 : Δ[B] ≫ (π g ⊗ₘ π h) = ∑ l : G, π l ≫ (ι l ≫ Δ[B] ≫ (π g ⊗ₘ π h)) := by
    conv_lhs => rw [← Category.id_comp (Δ[B] ≫ (π g ⊗ₘ π h)), ← htotal]
    simp only [Preadditive.sum_comp, Category.assoc]
  conv_lhs => rw [h1]
  rw [Finset.sum_eq_single (g * h)]
  · intro l _ hl; rw [simpleCurrent_comul_comp_eq_zero ι π hzero hfusion hl, Limits.comp_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end SimpleCurrentGrading

section SimpleCurrentGraded

variable {k : Type w} [Field k]
variable {G : Type*} [Group G]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- Identification of the convolution unit with the scaled unit-summand projector. -/
theorem simpleCurrent_one_eq_smul_biproductProj {B : C} [MonObj B] [ComonObj B]
    {X : G → C} (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g)
    (eOne : X 1 ≅ 𝟙_ C) {c : k} (hη : η[B] = eOne.inv ≫ ι 1)
    (hε : ε[B] = c • (π 1 ≫ eOne.hom)) : (1 : FrobConvEnd B) = c • biproductProj ι π 1 := by
  ext; simp [hε, hη, eOne.hom_inv_id_assoc]

/-- Evaluation of `convTrace eUnit` on the simple-current summand projectors. -/
theorem simpleCurrent_convTrace_biproductProj [DecidableEq G] {B : C} [MonObj B] [ComonObj B]
    {X : G → C} (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g)
    (hιπ_self : ∀ g, ι g ≫ π g = 𝟙 (X g)) (hιπ_ne : ∀ g h, g ≠ h → ι g ≫ π h = 0)
    (eOne : X 1 ≅ 𝟙_ C) {c : k} (hη : η[B] = eOne.inv ≫ ι 1)
    (hε : ε[B] = c • (π 1 ≫ eOne.hom)) (eUnit : End (𝟙_ C) ≃ₐ[k] k) (g : G) :
    convTrace eUnit (biproductProj ι π g) = if g = 1 then c else 0 := by
  rw [convTrace_biproductProj, hη, hε]
  by_cases hg : g = 1
  · subst hg; simp [reassoc_of% hιπ_self 1]
  · simp [hg, reassoc_of% hιπ_ne 1 g (Ne.symm hg)]

omit [Preadditive C] in
private lemma simpleCurrent_mul_unit_right {B : C} [MonObj B] {X : G → C}
    (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g) (hιπ_self : ∀ g, ι g ≫ π g = 𝟙 (X g))
    (eOne : X 1 ≅ 𝟙_ C) (hη : η[B] = eOne.inv ≫ ι 1) (g : G) :
    (ι g ⊗ₘ ι 1) ≫ μ[B] ≫ π g = X g ◁ eOne.hom ≫ (ρ_ (X g)).hom := by
  have h1 : X g ◁ eOne.inv ≫ (ι g ⊗ₘ ι 1) ≫ μ[B] ≫ π g = (ρ_ (X g)).hom := by
    calc X g ◁ eOne.inv ≫ (ι g ⊗ₘ ι 1) ≫ μ[B] ≫ π g
        = X g ◁ (eOne.inv ≫ ι 1) ≫ ι g ▷ B ≫ μ[B] ≫ π g := by
            rw [tensorHom_def'_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
      _ = ι g ▷ 𝟙_ C ≫ (B ◁ η[B] ≫ μ[B]) ≫ π g := by
            rw [← hη, whisker_exchange_assoc, Category.assoc]
      _ = (ρ_ (X g)).hom := by
            rw [MonObj.mul_one, rightUnitor_naturality_assoc, hιπ_self, Category.comp_id]
  rw [← h1, ← MonoidalCategory.whiskerLeft_comp_assoc, eOne.hom_inv_id, whiskerLeft_id,
    Category.id_comp]

private lemma simpleCurrent_comul_counit_left [MonoidalPreadditive C] [MonoidalLinear k C]
    {B : C} [ComonObj B] {X : G → C} (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g)
    (hιπ_self : ∀ g, ι g ≫ π g = 𝟙 (X g)) (eOne : X 1 ≅ 𝟙_ C) {c : k} (hc : c ≠ 0)
    (hε : ε[B] = c • (π 1 ≫ eOne.hom)) (h : G) :
    ι h ≫ Δ[B] ≫ (π 1 ⊗ₘ π h) = c⁻¹ • ((λ_ (X h)).inv ≫ eOne.inv ▷ X h) := by
  have h1 : c • (ι h ≫ Δ[B] ≫ (π 1 ⊗ₘ π h) ≫ eOne.hom ▷ X h) = (λ_ (X h)).inv := by
    calc c • (ι h ≫ Δ[B] ≫ (π 1 ⊗ₘ π h) ≫ eOne.hom ▷ X h)
        = ι h ≫ (Δ[B] ≫ (c • (π 1 ≫ eOne.hom)) ▷ B) ≫ 𝟙_ C ◁ π h := by
            rw [tensorHom_def_assoc, whisker_exchange, ← comp_whiskerRight_assoc,
              MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp,
              Linear.comp_smul, Category.assoc]
      _ = ι h ≫ (λ_ B).inv ≫ 𝟙_ C ◁ π h := by rw [← hε, ComonObj.counit_comul]
      _ = (λ_ (X h)).inv := by
            rw [leftUnitor_inv_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp,
              hιπ_self, whiskerLeft_id, Category.comp_id]
  calc ι h ≫ Δ[B] ≫ (π 1 ⊗ₘ π h)
      = (c⁻¹ • (c • (ι h ≫ Δ[B] ≫ (π 1 ⊗ₘ π h) ≫ eOne.hom ▷ X h))) ≫ eOne.inv ▷ X h := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul, Category.assoc, Category.assoc,
            Category.assoc, ← comp_whiskerRight, eOne.hom_inv_id, id_whiskerRight, Category.comp_id]
    _ = c⁻¹ • ((λ_ (X h)).inv ≫ eOne.inv ▷ X h) := by rw [h1, Linear.smul_comp]

section SimpleCurrentFinite

variable [Fintype G] [MonoidalPreadditive C] [MonoidalLinear k C]

private lemma sum_whiskerRight_eq {ι' : Type*} {Y Z W : C} (s : Finset ι') (f : ι' → (Y ⟶ Z)) :
    (∑ i ∈ s, f i) ▷ W = ∑ i ∈ s, f i ▷ W := by
  classical
  induction s using Finset.induction_on <;> simp [*]

private lemma simpleCurrent_comul_whiskerLeft_proj {B : C} [ComonObj B] {X : G → C}
    (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g) (htotal : ∑ g : G, π g ≫ ι g = 𝟙 B)
    (hzero : ∀ g h, g ≠ h → Subsingleton (X g ⟶ X h))
    (hfusion : ∀ g h : G, Nonempty (X g ⊗ X h ≅ X (g * h))) (h : G) :
    ι h ≫ Δ[B] ≫ B ◁ π h = (ι h ≫ Δ[B] ≫ (π 1 ⊗ₘ π h)) ≫ ι 1 ▷ X h := by
  classical
  have hid : B ◁ π h = (∑ x : G, (π x ≫ ι x) ▷ B) ≫ B ◁ π h := by
    rw [← sum_whiskerRight_eq, htotal, id_whiskerRight, Category.id_comp]
  calc ι h ≫ Δ[B] ≫ B ◁ π h
      = ι h ≫ Δ[B] ≫ (∑ x : G, (π x ≫ ι x) ▷ B) ≫ B ◁ π h := by conv_lhs => rw [hid]
    _ = ∑ x : G, (ι h ≫ Δ[B] ≫ (π x ⊗ₘ π h)) ≫ ι x ▷ X h := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [comp_whiskerRight_assoc, ← whisker_exchange, ← tensorHom_def_assoc]
    _ = (ι h ≫ Δ[B] ≫ (π 1 ⊗ₘ π h)) ≫ ι 1 ▷ X h := by
          rw [Finset.sum_eq_single (1 : G)]
          · intro x _ hx
            have hne : h ≠ x * h := fun heq ↦
              hx (mul_right_cancel (b := h) (by simpa only [one_mul] using heq.symm))
            rw [simpleCurrent_comul_comp_eq_zero ι π hzero hfusion hne, Limits.zero_comp]
          · intro hm; exact absurd (Finset.mem_univ (1 : G)) hm

section SimpleCurrentBody

variable {B : C} [MonObj B] [ComonObj B] [IsFrobeniusMonObj B] {X : G → C}
variable (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g)
variable (hιπ_self : ∀ g, ι g ≫ π g = 𝟙 (X g)) (htotal : ∑ g : G, π g ≫ ι g = 𝟙 B)
variable (hzero : ∀ g h, g ≠ h → Subsingleton (X g ⟶ X h)) (eOne : X 1 ≅ 𝟙_ C)
variable (hfusion : ∀ g h : G, Nonempty (X g ⊗ X h ≅ X (g * h)))
variable {c : k} (hc : c ≠ 0) (hη : η[B] = eOne.inv ≫ ι 1) (hε : ε[B] = c • (π 1 ≫ eOne.hom))

include hιπ_self htotal hzero eOne hfusion hc hη hε in
/-- **Frobenius cancellation (tensor side):**
$\mu_{g,h} \gg \Delta_{gh}^{g,h} = c^{-1} \cdot \mathrm{id}_{X_g \otimes X_h}$. -/
theorem simpleCurrent_mul_comp_comul_comp (g h : G) :
    ((ι g ⊗ₘ ι h) ≫ μ[B] ≫ π (g * h)) ≫ (ι (g * h) ≫ Δ[B] ≫ (π g ⊗ₘ π h)) =
      c⁻¹ • 𝟙 (X g ⊗ X h) := by
  calc ((ι g ⊗ₘ ι h) ≫ μ[B] ≫ π (g * h)) ≫ (ι (g * h) ≫ Δ[B] ≫ (π g ⊗ₘ π h))
      = (((ι g ⊗ₘ ι h) ≫ μ[B] ≫ π (g * h)) ≫ ι (g * h)) ≫
          (π (g * h) ≫ (ι (g * h) ≫ Δ[B] ≫ (π g ⊗ₘ π h))) := by
          simp only [Category.assoc, reassoc_of% hιπ_self (g * h)]
    _ = (ι g ⊗ₘ ι h) ≫ (B ◁ Δ[B] ≫ (α_ B B B).inv ≫ μ[B] ▷ B) ≫ (π g ⊗ₘ π h) := by
          rw [← simpleCurrent_mul_eq_comp ι π htotal hzero hfusion g h,
            ← simpleCurrent_comul_eq_comp ι π htotal hzero hfusion g h, Category.assoc,
            ← Category.assoc μ[B], ← FrobeniusMonObj.right_eq_mul_comp_comul,
            FrobeniusMonObj.right_def]
    _ = ι g ▷ X h ≫ B ◁ (ι h ≫ Δ[B]) ≫ (α_ B B B).inv ≫ (B ⊗ B) ◁ π h ≫ (μ[B] ≫ π g) ▷ X h := by
          rw [tensorHom_def_assoc (ι g) (ι h), tensorHom_def' (π g) (π h)]
          simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
          rw [← whisker_exchange_assoc μ[B] (π h), ← comp_whiskerRight]
    _ = ι g ▷ X h ≫ B ◁ (ι h ≫ Δ[B] ≫ B ◁ π h) ≫ (α_ B B (X h)).inv ≫ (μ[B] ≫ π g) ▷ X h := by
          rw [← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
          simp only [Category.assoc]
    _ = X g ◁ (ι h ≫ Δ[B] ≫ (π 1 ⊗ₘ π h)) ≫ (α_ (X g) (X 1) (X h)).inv ≫
          ((ι g ⊗ₘ ι 1) ≫ μ[B] ≫ π g) ▷ X h := by
          rw [simpleCurrent_comul_whiskerLeft_proj ι π htotal hzero hfusion h,
            MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
            associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
            ← comp_whiskerRight_assoc, ← comp_whiskerRight, ← tensorHom_def]
    _ = c⁻¹ • (X g ◁ (λ_ (X h)).inv ≫ X g ◁ (eOne.inv ▷ X h) ≫ (α_ (X g) (X 1) (X h)).inv ≫
          (X g ◁ eOne.hom) ▷ X h ≫ (ρ_ (X g)).hom ▷ X h) := by
          rw [simpleCurrent_comul_counit_left ι π hιπ_self eOne hc hε h,
            simpleCurrent_mul_unit_right ι π hιπ_self eOne hη g,
            MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
          simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = c⁻¹ • (X g ◁ (λ_ (X h)).inv ≫ (α_ (X g) (𝟙_ C) (X h)).inv ≫ (ρ_ (X g)).hom ▷ X h) := by
          rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
            ← MonoidalCategory.whiskerLeft_comp, eOne.inv_hom_id, whiskerLeft_id,
            id_whiskerRight, Category.id_comp]
    _ = c⁻¹ • 𝟙 (X g ⊗ X h) := by congr 1; monoidal

variable (eX : ∀ g, End (X g) ≃ₐ[k] k)

include hιπ_self htotal eX hzero eOne hfusion hc hη hε in
/-- **Frobenius cancellation (summand side):**
$\Delta_{gh}^{g,h} \gg \mu_{g,h} = c^{-1} \cdot \mathrm{id}_{X_{gh}}$. -/
theorem simpleCurrent_comul_comp_mul_comp (g h : G) :
    (ι (g * h) ≫ Δ[B] ≫ (π g ⊗ₘ π h)) ≫ ((ι g ⊗ₘ ι h) ≫ μ[B] ≫ π (g * h)) =
      c⁻¹ • 𝟙 (X (g * h)) := by
  obtain ⟨φ⟩ := hfusion g h
  let μgh : X g ⊗ X h ⟶ X (g * h) := (ι g ⊗ₘ ι h) ≫ μ[B] ≫ π (g * h)
  let Δgh : X (g * h) ⟶ X g ⊗ X h := ι (g * h) ≫ Δ[B] ≫ (π g ⊗ₘ π h)
  let α : k := eX (g * h) (End.of (φ.inv ≫ μgh))
  let β : k := eX (g * h) (End.of (Δgh ≫ φ.hom))
  have hμ : μgh = α • φ.hom := by
    rw [← Category.comp_id φ.hom, ← Linear.comp_smul,
      ← end_eq_smul_id_of_algEquiv (eX (g * h)) (φ.inv ≫ μgh), φ.hom_inv_id_assoc]
  have hΔ : Δgh = β • φ.inv := by
    rw [← Category.id_comp φ.inv, ← Linear.smul_comp,
      ← end_eq_smul_id_of_algEquiv (eX (g * h)) (Δgh ≫ φ.hom), Category.assoc,
      φ.hom_inv_id, Category.comp_id]
  have hprod : (α * β) • 𝟙 (X (g * h)) = c⁻¹ • 𝟙 (X (g * h)) := by
    calc (α * β) • 𝟙 (X (g * h)) = φ.inv ≫ ((α • φ.hom) ≫ (β • φ.inv)) ≫ φ.hom := by
          simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc,
            φ.inv_hom_id, Category.comp_id, mul_comm]
      _ = φ.inv ≫ (μgh ≫ Δgh) ≫ φ.hom := by rw [← hμ, ← hΔ]
      _ = c⁻¹ • 𝟙 (X (g * h)) := by
          rw [simpleCurrent_mul_comp_comul_comp ι π hιπ_self htotal hzero eOne hfusion hc hη hε g h,
            Linear.smul_comp, Linear.comp_smul, Category.id_comp, φ.inv_hom_id]
  have hscalar : α * β = c⁻¹ := by
    simpa only [End.of_smul, End.of_id, map_smul, map_one, smul_eq_mul, mul_one] using
      congrArg (fun f : X (g * h) ⟶ X (g * h) ↦ eX (g * h) (End.of f)) hprod
  change Δgh ≫ μgh = _; rw [hΔ, hμ]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, φ.inv_hom_id, hscalar]

include hιπ_self htotal eX hzero eOne hfusion hc hη hε in
/-- Automatic invertibility of every multiplication component $\mu_{g,h} : X_g \otimes X_h \to
X_{gh}$. -/
theorem simpleCurrent_isIso_mul_comp (g h : G) : IsIso ((ι g ⊗ₘ ι h) ≫ μ[B] ≫ π (g * h)) := by
  refine ⟨⟨c • (ι (g * h) ≫ Δ[B] ≫ (π g ⊗ₘ π h)), ?_, ?_⟩⟩
  · rw [Linear.comp_smul, simpleCurrent_mul_comp_comul_comp ι π hιπ_self htotal hzero eOne
      hfusion hc hη hε g h, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rw [Linear.smul_comp, simpleCurrent_comul_comp_mul_comp ι π hιπ_self htotal hzero eOne
      hfusion hc hη hε eX g h, smul_smul, mul_inv_cancel₀ hc, one_smul]

include hιπ_self htotal eX hzero eOne hfusion hc hη hε in
/-- Projector convolution multiplication law:
`biproductProj ι π g * biproductProj ι π h = c⁻¹ • biproductProj ι π (g * h)`. -/
theorem simpleCurrent_biproductProj_mul (g h : G) :
    biproductProj ι π g * biproductProj ι π h = c⁻¹ • biproductProj ι π (g * h) := by
  ext; simp only [FrobConvEnd.mul_hom, FrobConvEnd.smul_hom, biproductProj_hom]
  calc Δ[B] ≫ ((π g ≫ ι g) ⊗ₘ (π h ≫ ι h)) ≫ μ[B]
      = (Δ[B] ≫ (π g ⊗ₘ π h)) ≫ ((ι g ⊗ₘ ι h) ≫ μ[B]) := by
          rw [← tensorHom_comp_tensorHom_assoc, Category.assoc]
    _ = π (g * h) ≫ ((ι (g * h) ≫ Δ[B] ≫ (π g ⊗ₘ π h)) ≫ ((ι g ⊗ₘ ι h) ≫ μ[B] ≫ π (g * h))) ≫
            ι (g * h) := by
          conv_lhs =>
            rw [simpleCurrent_comul_eq_comp ι π htotal hzero hfusion g h,
              simpleCurrent_mul_eq_comp ι π htotal hzero hfusion g h]
          simp only [Category.assoc]
    _ = c⁻¹ • (π (g * h) ≫ ι (g * h)) := by
          rw [simpleCurrent_comul_comp_mul_comp ι π hιπ_self htotal hzero eOne hfusion
            hc hη hε eX g h, Linear.smul_comp, Linear.comp_smul, Category.id_comp]

variable (hιπ_ne : ∀ g h, g ≠ h → ι g ≫ π h = 0)

include hιπ_self hιπ_ne htotal eX hzero eOne hfusion hc hη hε in
/-- **Simple-Current Graded Convolution Isomorphism.** The rescaled projectors
$c \cdot p_g \mapsto e_g$ define a $k$-algebra isomorphism
`FrobConvEnd B ≃ₐ[k] MonoidAlgebra k G`. -/
noncomputable def simpleCurrentConvEquiv : FrobConvEnd B ≃ₐ[k] MonoidAlgebra k G := by
  classical
  let mHom : G →* FrobConvEnd B :=
    { toFun := fun g ↦ c • biproductProj ι π g
      map_one' := (simpleCurrent_one_eq_smul_biproductProj ι π eOne hη hε).symm
      map_mul' := fun g h ↦ by
        rw [smul_mul_smul_comm, simpleCurrent_biproductProj_mul ι π hιπ_self htotal hzero eOne
          hfusion hc hη hε eX g h, smul_smul, mul_assoc, mul_inv_cancel₀ hc, mul_one] }
  let fromAlg := MonoidAlgebra.lift k (FrobConvEnd B) G mHom
  let toFun : FrobConvEnd B → MonoidAlgebra k G :=
    fun f ↦ ∑ g : G, MonoidAlgebra.single g (c⁻¹ * eX g (End.of (ι g ≫ f.hom ≫ π g)))
  have hlift : ∀ g r, fromAlg (MonoidAlgebra.single g r) = (r * c) • biproductProj ι π g :=
    fun g r ↦ by
      change MonoidAlgebra.lift k (FrobConvEnd B) G mHom (MonoidAlgebra.single g r) = _
      rw [MonoidAlgebra.lift_single]; simp only [mHom, MonoidHom.coe_mk, OneHom.coe_mk, smul_smul]
  have hleft : Function.LeftInverse toFun fromAlg := fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [toFun]
    | add _ _ hx hy =>
      simp only [map_add, toFun, FrobConvEnd.add_hom, Preadditive.add_comp, Preadditive.comp_add,
        End.of_add, map_add, mul_add, MonoidAlgebra.single_add, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
    | single g r =>
      rw [hlift g r]; dsimp only [toFun]; rw [Finset.sum_eq_single g]
      · simp only [FrobConvEnd.smul_hom, biproductProj_hom, Linear.smul_comp, Linear.comp_smul,
          ← Category.assoc, hιπ_self, Category.id_comp, End.of_smul, End.of_id, map_smul, map_one,
          smul_eq_mul, mul_one]
        rw [mul_comm r c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      · intro h _ hhg
        simp only [FrobConvEnd.smul_hom, biproductProj_hom, Linear.smul_comp, Linear.comp_smul,
          ← Category.assoc, hιπ_ne h g hhg, Limits.zero_comp, smul_zero, End.of_zero, map_zero,
          mul_zero, MonoidAlgebra.single_zero]
      · intro hm; exact absurd (Finset.mem_univ g) hm
  have hright : Function.RightInverse toFun fromAlg := fun f ↦ by
    dsimp only [toFun]; rw [map_sum]; ext; simp only [FrobConvEnd.sum_hom]
    have hterm : ∀ g : G,
        (fromAlg (MonoidAlgebra.single g (c⁻¹ * eX g (End.of (ι g ≫ f.hom ≫ π g))))).hom =
          eX g (End.of (ι g ≫ f.hom ≫ π g)) • (π g ≫ ι g) := fun g ↦ by
      rw [hlift, FrobConvEnd.smul_hom, biproductProj_hom, mul_assoc, mul_comm (eX g _),
        ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    simp_rw [hterm]; exact (hom_eq_sum_biproductProj ι π htotal eX hzero f.hom).symm
  exact (AlgEquiv.ofBijective fromAlg ⟨hleft.injective, hright.surjective⟩).symm

include hιπ_self hιπ_ne htotal eX hzero eOne hfusion hc hη hε in
/-- Inverse evaluation of `simpleCurrentConvEquiv` on `MonoidAlgebra.single g r`. -/
@[simp]
theorem simpleCurrentConvEquiv_symm_single (g : G) (r : k) :
    (simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne).symm
        (MonoidAlgebra.single g r) = (r * c) • biproductProj ι π g := by
  dsimp only [simpleCurrentConvEquiv]
  change MonoidAlgebra.lift k (FrobConvEnd B) G _ (MonoidAlgebra.single g r) = _
  rw [MonoidAlgebra.lift_single]; simp only [MonoidHom.coe_mk, OneHom.coe_mk, smul_smul]

include hιπ_self hιπ_ne htotal eX hzero eOne hfusion hc hη hε in
/-- Forward evaluation on a scaled projector: `c • biproductProj ι π g ↦ single g 1`. -/
theorem simpleCurrentConvEquiv_smul_biproductProj (g : G) :
    simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne
        (c • biproductProj ι π g) = MonoidAlgebra.single g 1 :=
  (simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne).symm.injective
    (by simp [one_mul])

include hιπ_self hιπ_ne htotal eX hzero eOne hfusion hc hη hε in
/-- Forward evaluation on an unscaled projector: `biproductProj ι π g ↦ single g c⁻¹`. -/
@[simp]
theorem simpleCurrentConvEquiv_biproductProj (g : G) :
    simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne
        (biproductProj ι π g) = MonoidAlgebra.single g c⁻¹ :=
  (simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne).symm.injective
    (by simp [inv_mul_cancel₀ hc])

include hιπ_self hιπ_ne htotal eX hzero eOne hfusion hc hη hε in
/-- Forward evaluation of `simpleCurrentConvEquiv` on `f : FrobConvEnd B`. -/
theorem simpleCurrentConvEquiv_apply (f : FrobConvEnd B) :
    simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne f =
      ∑ g : G, MonoidAlgebra.single g (c⁻¹ * eX g (End.of (ι g ≫ f.hom ≫ π g))) := by
  let e := simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne
  refine e.symm.injective ?_
  rw [AlgEquiv.symm_apply_apply, map_sum]; ext
  simp only [e, simpleCurrentConvEquiv_symm_single, FrobConvEnd.sum_hom, FrobConvEnd.smul_hom,
    biproductProj_hom]
  conv_lhs => rw [hom_eq_sum_biproductProj ι π htotal eX hzero f.hom]
  refine Finset.sum_congr rfl fun g _ ↦ by
    rw [mul_assoc, mul_comm (eX g _) c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

include hιπ_self hιπ_ne htotal eX hzero eOne hfusion hc hη hε in
/-- **Frobenius functional match.** Under `simpleCurrentConvEquiv`, `convTrace eUnit` equals
$c^2$ times `PaperLib.MonoidAlgebra.identityTrace k G`. -/
theorem convTrace_eq_sq_mul_identityTrace (eUnit : End (𝟙_ C) ≃ₐ[k] k) (f : FrobConvEnd B) :
    convTrace eUnit f = (c * c) * PaperLib.MonoidAlgebra.identityTrace k G
      (simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne f) := by
  classical
  let e := simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne
  suffices h : ∀ x, convTrace eUnit (e.symm x) =
      (c * c) * PaperLib.MonoidAlgebra.identityTrace k G x by
    simpa only [AlgEquiv.symm_apply_apply] using h (e f)
  intro x; induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, mul_add, hx, hy]
  | single g r =>
    simp only [e, simpleCurrentConvEquiv_symm_single, map_smul, smul_eq_mul,
      simpleCurrent_convTrace_biproductProj ι π hιπ_self hιπ_ne eOne hη hε eUnit g,
      PaperLib.MonoidAlgebra.identityTrace_single]
    by_cases hg : g = 1
    · simp only [hg, ite_true]; ring
    · simp [hg]

include hιπ_self hιπ_ne htotal eX hzero eOne hfusion hc hη hε in
/-- For any simple-current graded Frobenius monoid object over a field $k$, `convTrace eUnit` is a
symmetric Frobenius functional on `FrobConvEnd B`. -/
theorem isSymmetricFrobeniusFunctional_convTrace_of_simpleCurrent (eUnit : End (𝟙_ C) ≃ₐ[k] k) :
    (convTrace (B := B) eUnit).IsSymmetricFrobeniusFunctional := by
  let e := simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne
  have htr : ∀ f, convTrace eUnit f =
      (c * c) * PaperLib.MonoidAlgebra.identityTrace k G (e f) :=
    convTrace_eq_sq_mul_identityTrace ι π hιπ_self htotal hzero eOne hfusion hc hη hε eX hιπ_ne
      eUnit
  have hcc : c * c ≠ 0 := mul_ne_zero hc hc
  have hid := PaperLib.MonoidAlgebra.isSymmetricFrobeniusFunctional_identityTrace
    (R := k) (G := G)
  refine ⟨LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun f hf ↦ ?_, fun g hg ↦ ?_⟩, fun f g ↦ ?_⟩
  · refine e.injective <| (map_zero e).symm ▸ hid.isFrobeniusFunctional.eq_zero_of_forall_left
      fun y ↦ (mul_eq_zero.mp ?_).resolve_left hcc
    simpa only [htr, map_mul e, AlgEquiv.apply_symm_apply] using hf (e.symm y)
  · refine e.injective <| (map_zero e).symm ▸ hid.isFrobeniusFunctional.eq_zero_of_forall_right
      fun x ↦ (mul_eq_zero.mp ?_).resolve_left hcc
    simpa only [htr, map_mul e, AlgEquiv.apply_symm_apply] using hg (e.symm x)
  · rw [htr, htr, map_mul e, map_mul e, PaperLib.MonoidAlgebra.identityTrace_mul_comm]

end SimpleCurrentBody

/-- Exact Frobenius functional match when $c = 1$. -/
theorem convTrace_eq_identityTrace_of_one {B : C} [MonObj B] [ComonObj B] [IsFrobeniusMonObj B]
    {X : G → C} (ι : ∀ g, X g ⟶ B) (π : ∀ g, B ⟶ X g)
    (hιπ_self : ∀ g, ι g ≫ π g = 𝟙 (X g)) (htotal : ∑ g : G, π g ≫ ι g = 𝟙 B)
    (hzero : ∀ g h, g ≠ h → Subsingleton (X g ⟶ X h)) (eOne : X 1 ≅ 𝟙_ C)
    (hfusion : ∀ g h : G, Nonempty (X g ⊗ X h ≅ X (g * h)))
    (hη : η[B] = eOne.inv ≫ ι 1) (hε : ε[B] = (1 : k) • (π 1 ≫ eOne.hom))
    (eX : ∀ g, End (X g) ≃ₐ[k] k) (hιπ_ne : ∀ g h, g ≠ h → ι g ≫ π h = 0)
    (eUnit : End (𝟙_ C) ≃ₐ[k] k) (f : FrobConvEnd B) :
    convTrace eUnit f = PaperLib.MonoidAlgebra.identityTrace k G
      (simpleCurrentConvEquiv ι π hιπ_self htotal hzero eOne hfusion one_ne_zero hη hε
        eX hιπ_ne f) := by
  simpa only [one_mul] using convTrace_eq_sq_mul_identityTrace ι π hιπ_self htotal hzero eOne
    hfusion one_ne_zero hη hε eX hιπ_ne eUnit f

end SimpleCurrentFinite

end SimpleCurrentGraded

/-! ### 6. Concrete Non-Degenerate Witness in `Rep ℚ (Multiplicative (ZMod 2))` -/

section ZModTwoWitness

open scoped TensorProduct

private abbrev C2 := Multiplicative (ZMod 2)

private lemma zmodTwo_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private def zmodTwoChar (g h : C2) : ℚ := if g.toAdd = 0 ∨ h.toAdd = 0 then 1 else -1

private lemma zmodTwoChar_comm (g h : C2) : zmodTwoChar g h = zmodTwoChar h g := by
  simp only [zmodTwoChar, or_comm]

private lemma zmodTwoChar_mul_right (g h₁ h₂ : C2) :
    zmodTwoChar g (h₁ * h₂) = zmodTwoChar g h₁ * zmodTwoChar g h₂ := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [zmodTwoChar, toAdd_mul]
  rcases zmodTwo_cases g.toAdd with hg | hg <;> rcases zmodTwo_cases h₁.toAdd with h1 | h1 <;>
    rcases zmodTwo_cases h₂.toAdd with h2 | h2 <;> simp [hg, h1, h2, h11]

private lemma zmodTwoChar_mul_left (g₁ g₂ h : C2) :
    zmodTwoChar (g₁ * g₂) h = zmodTwoChar g₁ h * zmodTwoChar g₂ h := by
  rw [zmodTwoChar_comm (g₁ * g₂), zmodTwoChar_mul_right, zmodTwoChar_comm h g₁,
    zmodTwoChar_comm h g₂]

private def zmodTwoSignRep (g : C2) : Representation ℚ C2 ℚ where
  toFun h := zmodTwoChar g h • LinearMap.id
  map_one' := LinearMap.ext fun _ ↦ by simp [zmodTwoChar]
  map_mul' h₁ h₂ := LinearMap.ext fun _ ↦ by simp [zmodTwoChar_mul_right]; ring

/-- The rank-$2$ $C_2$-graded representation $\mathbb{Q} \oplus \mathbb{Q}_{\mathrm{sgn}}$ of
$C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
@[expose]
def zmodTwoGradedRep : Representation ℚ (Multiplicative (ZMod 2)) (ℚ × ℚ) where
  toFun h :=
    { toFun := fun p ↦ (p.1, (if h.toAdd = 0 then (1 : ℚ) else -1) * p.2)
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_one' := LinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp
  map_mul' h₁ h₂ := LinearMap.ext fun ⟨_, y⟩ ↦ by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    ext
    · rfl
    · change (if (h₁ * h₂).toAdd = 0 then (1 : ℚ) else -1) * y =
        (if h₁.toAdd = 0 then (1 : ℚ) else -1) * ((if h₂.toAdd = 0 then (1 : ℚ) else -1) * y)
      rw [toAdd_mul]
      rcases zmodTwo_cases h₁.toAdd with a | a <;> rcases zmodTwo_cases h₂.toAdd with b | b <;>
        simp [a, b, h11]

/-- The rank-$2$ $C_2$-graded commutative Frobenius monoid object
$\mathbb{Q} \oplus \mathbb{Q}_{\mathrm{sgn}}$ in $\mathrm{Rep}_{\mathbb{Q}}(C_2)$. -/
abbrev zmodTwoGradedFrobObj : Rep.{0} ℚ (Multiplicative (ZMod 2)) := Rep.of zmodTwoGradedRep

/-- Internal monoid structure on `zmodTwoGradedFrobObj`. -/
noncomputable instance instMonObjZModTwoGradedFrobObj : MonObj zmodTwoGradedFrobObj where
  one := Rep.ofHom ⟨LinearMap.inl ℚ ℚ ℚ,
    fun _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [zmodTwoGradedRep]⟩
  mul := Rep.ofHom ⟨TensorProduct.lift
      { toFun := fun p : ℚ × ℚ ↦
          { toFun := fun q : ℚ × ℚ ↦ (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1),
            map_add' := fun _ _ ↦ by ext <;> simp <;> ring,
            map_smul' := fun _ _ ↦ by ext <;> simp <;> ring },
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring,
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring },
    fun g ↦ TensorProduct.ext' fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
      ext <;> dsimp [zmodTwoGradedRep] <;> split_ifs <;> ring⟩
  one_mul := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext' fun r ⟨a, b⟩ ↦ by ext <;> simp
  mul_one := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext' fun ⟨a, b⟩ r ↦ by ext <;> simp <;> ring
  mul_assoc := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext_threefold fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ ↦ by ext <;> simp <;> ring

/-- Internal comonoid structure on `zmodTwoGradedFrobObj`. -/
noncomputable instance instComonObjZModTwoGradedFrobObj : ComonObj zmodTwoGradedFrobObj where
  counit := Rep.ofHom ⟨LinearMap.fst ℚ ℚ ℚ, fun _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ rfl⟩
  comul := Rep.ofHom ⟨{
      toFun := fun p : ℚ × ℚ ↦ (p.1, p.2) ⊗ₜ[ℚ] ((1 : ℚ), 0) + (p.2, p.1) ⊗ₜ[ℚ] ((0 : ℚ), 1),
      map_add' := fun p q ↦ by
        change ((p.1, p.2) + (q.1, q.2)) ⊗ₜ[ℚ] _ + ((p.2, p.1) + (q.2, q.1)) ⊗ₜ[ℚ] _ = _
        rw [TensorProduct.add_tmul, TensorProduct.add_tmul]; abel,
      map_smul' := fun r p ↦ by
        change (r • (p.1, p.2)) ⊗ₜ[ℚ] _ + (r • (p.2, p.1)) ⊗ₜ[ℚ] _ = _
        rw [RingHom.id_apply, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul'] },
    fun g ↦ LinearMap.ext fun ⟨a, b⟩ ↦ by
      let s : ℚ := if g.toAdd = 0 then 1 else -1
      have hsq : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
      change (a, s * b) ⊗ₜ[ℚ] ((1 : ℚ), 0) + (s * b, a) ⊗ₜ[ℚ] ((0 : ℚ), 1) =
        (a, s * b) ⊗ₜ[ℚ] ((1 : ℚ), s * 0) + (b, s * a) ⊗ₜ[ℚ] ((0 : ℚ), s * 1)
      simp only [mul_zero, mul_one]; congr 1
      have hs : ((0 : ℚ), s) = s • ((0 : ℚ), (1 : ℚ)) := by ext <;> simp
      rw [hs, TensorProduct.tmul_smul, TensorProduct.smul_tmul']; congr 1
      ext <;> simp [← mul_assoc, hsq]⟩
  counit_comul := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ⟨a, b⟩ ↦ by
    change (a : ℚ) ⊗ₜ[ℚ] ((1 : ℚ), 0) + (b : ℚ) ⊗ₜ[ℚ] ((0 : ℚ), 1) = (1 : ℚ) ⊗ₜ[ℚ] (a, b)
    have ha : (a : ℚ) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) = (1 : ℚ) ⊗ₜ[ℚ] (a, (0 : ℚ)) := by
      simpa using TensorProduct.smul_tmul (R := ℚ) a (1 : ℚ) ((1 : ℚ), (0 : ℚ))
    have hb : (b : ℚ) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) = (1 : ℚ) ⊗ₜ[ℚ] ((0 : ℚ), b) := by
      simpa using TensorProduct.smul_tmul (R := ℚ) b (1 : ℚ) ((0 : ℚ), (1 : ℚ))
    rw [ha, hb, ← TensorProduct.tmul_add]; congr 1; ext <;> simp
  comul_counit := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ⟨a, b⟩ ↦ by
    change (a, b) ⊗ₜ[ℚ] (1 : ℚ) + (b, a) ⊗ₜ[ℚ] (0 : ℚ) = (a, b) ⊗ₜ[ℚ] (1 : ℚ); simp
  comul_assoc := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ⟨a, b⟩ ↦ by
    let e₀ : ℚ × ℚ := (1, 0); let e₁ : ℚ × ℚ := (0, 1)
    simp only [Rep.hom_comp, Rep.hom_whiskerLeft, Rep.hom_whiskerRight, Rep.hom_hom_associator,
      Rep.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_lTensor, LinearMap.coe_mk, AddHom.coe_mk,
      Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.comp_apply,
      Representation.TensorProduct.toLinearMap_assoc, LinearEquiv.coe_coe, map_add]
    change (a, b) ⊗ₜ[ℚ] (e₀ ⊗ₜ[ℚ] e₀ + e₁ ⊗ₜ[ℚ] e₁) + (b, a) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₀ + e₀ ⊗ₜ[ℚ] e₁) =
      TensorProduct.assoc ℚ _ _ _ (((a, b) ⊗ₜ[ℚ] e₀ + (b, a) ⊗ₜ[ℚ] e₁) ⊗ₜ[ℚ] e₀) +
      TensorProduct.assoc ℚ _ _ _ (((b, a) ⊗ₜ[ℚ] e₀ + (a, b) ⊗ₜ[ℚ] e₁) ⊗ₜ[ℚ] e₁)
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, TensorProduct.assoc_tmul]
    abel

/-- `zmodTwoGradedFrobObj` is a Frobenius monoid object. -/
instance instIsFrobeniusMonObjZModTwoGradedFrobObj : IsFrobeniusMonObj zmodTwoGradedFrobObj where
  left_eq_right := by
    rw [FrobeniusMonObj.left_def, FrobeniusMonObj.right_def]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      TensorProduct.ext' fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ ?_
    let e₀ : ℚ × ℚ := (1, 0); let e₁ : ℚ × ℚ := (0, 1)
    have hlin : ∀ x y : ℚ × ℚ, x ⊗ₜ[ℚ] y = (x.1 * y.1) • (e₀ ⊗ₜ[ℚ] e₀) +
        (x.1 * y.2) • (e₀ ⊗ₜ[ℚ] e₁) + (x.2 * y.1) • (e₁ ⊗ₜ[ℚ] e₀) +
        (x.2 * y.2) • (e₁ ⊗ₜ[ℚ] e₁) := fun x y ↦ by
      have hx : x = x.1 • e₀ + x.2 • e₁ := by ext <;> simp [e₀, e₁]
      have hy : y = y.1 • e₀ + y.2 • e₁ := by ext <;> simp [e₀, e₁]
      conv_lhs => rw [hx, hy]; simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul]
      module
    have heq : (a₁, b₁) ⊗ₜ[ℚ] (a₂, b₂) + (b₁, a₁) ⊗ₜ[ℚ] (b₂, a₂) =
        (a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂) ⊗ₜ[ℚ] e₀ +
        (a₁ * b₂ + b₁ * a₂, a₁ * a₂ + b₁ * b₂) ⊗ₜ[ℚ] e₁ := by
      rw [hlin (a₁, b₁) (a₂, b₂), hlin (b₁, a₁) (b₂, a₂),
        hlin (a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂) e₀,
        hlin (a₁ * b₂ + b₁ * a₂, a₁ * a₂ + b₁ * b₂) e₁]; simp only [e₀, e₁]; module
    simpa [MonObj.mul, ComonObj.comul, TensorProduct.add_tmul, TensorProduct.tmul_add, e₀, e₁]
      using heq

/-- `zmodTwoGradedFrobObj` is a commutative monoid object. -/
instance instIsCommMonObjZModTwoGradedFrobObj : IsCommMonObj zmodTwoGradedFrobObj where
  mul_comm := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext' fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext <;> simp [MonObj.mul] <;> ring

/-- Braiding invariance of the Frobenius coevaluation of `zmodTwoGradedFrobObj`. -/
theorem one_comul_braiding_zmodTwoGraded :
    η[zmodTwoGradedFrobObj] ≫ Δ[zmodTwoGradedFrobObj] ≫
        (β_ zmodTwoGradedFrobObj zmodTwoGradedFrobObj).hom =
      η[zmodTwoGradedFrobObj] ≫ Δ[zmodTwoGradedFrobObj] :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun (r : ℚ) ↦ by
    have hr1 : ((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] (r, (0 : ℚ)) = (r, (0 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) := by
      simpa using (TensorProduct.smul_tmul (R := ℚ) r ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ))).symm
    have hr2 : ((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), r) = ((0 : ℚ), r) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) := by
      simpa using (TensorProduct.smul_tmul (R := ℚ) r ((0 : ℚ), (1 : ℚ)) ((0 : ℚ), (1 : ℚ))).symm
    simpa [MonObj.one, ComonObj.comul] using congrArg₂ (· + ·) hr1 hr2

/-- Cocommutativity of `zmodTwoGradedFrobObj`, deduced via the braided Abrams--Kock theorem. -/
instance instIsCommComonObjZModTwoGradedFrobObj : IsCommComonObj zmodTwoGradedFrobObj :=
  isCommComonObj_of_braided_commFrobenius zmodTwoGradedFrobObj one_comul_braiding_zmodTwoGraded

private abbrev zmodTwoSummand (g : C2) : Rep.{0} ℚ C2 := Rep.of (zmodTwoSignRep g)

private def zmodTwoEndEquivOfRep (ρ : Representation ℚ C2 ℚ) : End (Rep.of ρ) ≃ₐ[ℚ] ℚ where
  toFun f := f.asHom.hom (1 : ℚ)
  invFun r := algebraMap ℚ (End (Rep.of ρ)) r
  left_inv f := End.ext <| Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun r ↦ by
      change (f.asHom.hom 1) * r = f.asHom.hom r
      simpa [mul_comm] using (map_smul f.asHom.hom.toLinearMap r (1 : ℚ)).symm
  right_inv r := by change r • (1 : ℚ) = r; simp
  map_mul' f g := by
    change f.asHom.hom (g.asHom.hom 1) = f.asHom.hom 1 * g.asHom.hom 1
    simpa [mul_comm] using map_smul f.asHom.hom.toLinearMap (g.asHom.hom 1) (1 : ℚ)
  map_add' _ _ := rfl
  commutes' r := by change r • (1 : ℚ) = r; simp

/-- Canonical scalar identification
`End (𝟙_ (Rep.{0} ℚ (Multiplicative (ZMod 2)))) ≃ₐ[ℚ] ℚ`. -/
noncomputable def zmodTwoUnitEquiv : End (𝟙_ (Rep.{0} ℚ (Multiplicative (ZMod 2)))) ≃ₐ[ℚ] ℚ :=
  zmodTwoEndEquivOfRep (Representation.trivial ℚ C2 ℚ)

/-- Evaluation of `zmodTwoUnitEquiv` on an endomorphism of the tensor unit. -/
theorem zmodTwoUnitEquiv_apply (f : End (𝟙_ (Rep.{0} ℚ (Multiplicative (ZMod 2))))) :
    zmodTwoUnitEquiv f = f.asHom.hom (1 : ℚ) := by
  dsimp only [zmodTwoUnitEquiv, zmodTwoEndEquivOfRep]; rfl

private def zmodTwoι (g : C2) : zmodTwoSummand g ⟶ zmodTwoGradedFrobObj :=
  Rep.ofHom ⟨if g.toAdd = 0 then LinearMap.inl ℚ ℚ ℚ else LinearMap.inr ℚ ℚ ℚ,
    fun h ↦ LinearMap.ext fun r ↦ by
      rcases zmodTwo_cases g.toAdd with hg | hg <;> by_cases hh : h = 1 <;>
        ext <;> simp [hg, hh, zmodTwoGradedRep, zmodTwoSignRep, zmodTwoChar]⟩

private def zmodTwoπ (g : C2) : zmodTwoGradedFrobObj ⟶ zmodTwoSummand g :=
  Rep.ofHom ⟨if g.toAdd = 0 then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ,
    fun h ↦ LinearMap.ext fun ⟨a, b⟩ ↦ by
      rcases zmodTwo_cases g.toAdd with hg | hg <;> by_cases hh : h = 1 <;>
        simp [hg, hh, zmodTwoGradedRep, zmodTwoSignRep, zmodTwoChar]⟩

private lemma zmodTwo_ι_π_self (g : C2) : zmodTwoι g ≫ zmodTwoπ g = 𝟙 (zmodTwoSummand g) :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun r ↦ by
    rcases zmodTwo_cases g.toAdd with hg | hg <;> simp [zmodTwoι, zmodTwoπ, hg]

private lemma zmodTwo_ι_π_ne (g h : C2) (hne : g ≠ h) : zmodTwoι g ≫ zmodTwoπ h = 0 :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun r ↦ by
    rcases zmodTwo_cases g.toAdd with hg | hg <;> rcases zmodTwo_cases h.toAdd with hh | hh <;>
      first | exact absurd (Multiplicative.toAdd.injective (hg.trans hh.symm)) hne
            | simp [zmodTwoι, zmodTwoπ, hg, hh]

private lemma zmodTwo_univ :
    (Finset.univ : Finset C2) = {1, Multiplicative.ofAdd (1 : ZMod 2)} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases zmodTwo_cases x.toAdd with h | h <;>
    [exact Or.inl (Multiplicative.toAdd.injective h);
     exact Or.inr (Multiplicative.toAdd.injective h)]

private lemma zmodTwo_ne : (1 : C2) ≠ Multiplicative.ofAdd (1 : ZMod 2) := fun h ↦
  absurd (congrArg Multiplicative.toAdd h) (by decide)

private lemma zmodTwo_total : ∑ g : C2, zmodTwoπ g ≫ zmodTwoι g = 𝟙 zmodTwoGradedFrobObj := by
  rw [zmodTwo_univ, Finset.sum_pair zmodTwo_ne]
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ⟨_, _⟩ ↦ ?_
  ext <;> simp [Rep.add_hom, zmodTwoι, zmodTwoπ]

private lemma zmodTwo_subsingleton (g h : C2) (hne : g ≠ h) :
    Subsingleton (zmodTwoSummand g ⟶ zmodTwoSummand h) := by
  have hzero : ∀ f : zmodTwoSummand g ⟶ zmodTwoSummand h, f = 0 := fun f ↦
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun r ↦ by
      have hi := Rep.hom_comm_apply f (Multiplicative.ofAdd (1 : ZMod 2)) r
      change f.hom (zmodTwoChar g (Multiplicative.ofAdd 1) • r) =
        zmodTwoChar h (Multiplicative.ofAdd 1) • f.hom r at hi
      rw [map_smul] at hi
      change zmodTwoChar g (Multiplicative.ofAdd 1) * f.hom r =
        zmodTwoChar h (Multiplicative.ofAdd 1) * f.hom r at hi
      change f.hom r = 0
      rcases zmodTwo_cases g.toAdd with hg | hg <;> rcases zmodTwo_cases h.toAdd with hh | hh
      · exact absurd (Multiplicative.toAdd.injective (hg.trans hh.symm)) hne
      · simp [zmodTwoChar, hg, hh] at hi; linarith
      · simp [zmodTwoChar, hg, hh] at hi; linarith
      · exact absurd (Multiplicative.toAdd.injective (hg.trans hh.symm)) hne
  exact ⟨fun f₁ f₂ ↦ by rw [hzero f₁, hzero f₂]⟩

private noncomputable def zmodTwoOneIso : zmodTwoSummand 1 ≅ 𝟙_ (Rep.{0} ℚ C2) :=
  Rep.mkIso
    { toLinearEquiv := LinearEquiv.refl ℚ ℚ
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ by simp [zmodTwoSignRep, zmodTwoChar] }

private lemma zmodTwo_fusion (g h : C2) :
    Nonempty (zmodTwoSummand g ⊗ zmodTwoSummand h ≅ zmodTwoSummand (g * h)) :=
  ⟨Rep.mkIso
    { toLinearEquiv := TensorProduct.lid ℚ ℚ
      isIntertwining' := fun x ↦ TensorProduct.ext' fun a b ↦ by
        change (zmodTwoChar g x * a) * (zmodTwoChar h x * b) = zmodTwoChar (g * h) x * (a * b)
        rw [zmodTwoChar_mul_left]; ring }⟩

private lemma zmodTwo_hη : η[zmodTwoGradedFrobObj] = zmodTwoOneIso.inv ≫ zmodTwoι 1 :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
    Prod.ext rfl (by simp [MonObj.one, zmodTwoι, zmodTwoOneIso])

private lemma zmodTwo_hε :
    ε[zmodTwoGradedFrobObj] = (1 : ℚ) • (zmodTwoπ 1 ≫ zmodTwoOneIso.hom) :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ⟨_, _⟩ ↦ by
    simp [ComonObj.counit, zmodTwoπ, zmodTwoOneIso]

/-- Concrete non-degenerate isomorphism
`FrobConvEnd zmodTwoGradedFrobObj ≃ₐ[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod 2))`. -/
noncomputable def zmodTwoGradedConvEquiv :
    FrobConvEnd zmodTwoGradedFrobObj ≃ₐ[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  simpleCurrentConvEquiv zmodTwoι zmodTwoπ zmodTwo_ι_π_self zmodTwo_total zmodTwo_subsingleton
    zmodTwoOneIso zmodTwo_fusion one_ne_zero zmodTwo_hη zmodTwo_hε
    (fun g ↦ zmodTwoEndEquivOfRep (zmodTwoSignRep g)) zmodTwo_ι_π_ne

/-- Explicit formula for `zmodTwoGradedConvEquiv` on `FrobConvEnd zmodTwoGradedFrobObj`. -/
theorem zmodTwoGradedConvEquiv_apply (f : FrobConvEnd zmodTwoGradedFrobObj) :
    zmodTwoGradedConvEquiv f = MonoidAlgebra.single 1 (f.hom.hom (1, 0)).1 +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (f.hom.hom (0, 1)).2 := by
  dsimp only [zmodTwoGradedConvEquiv]
  rw [simpleCurrentConvEquiv_apply, zmodTwo_univ, Finset.sum_pair zmodTwo_ne]
  simp [zmodTwoEndEquivOfRep, zmodTwoι, zmodTwoπ, one_ne_zero]

/-- Exact Frobenius trace match on the concrete $C_2$-graded witness. -/
theorem convTrace_zmodTwoGraded_eq_identityTrace (f : FrobConvEnd zmodTwoGradedFrobObj) :
    convTrace zmodTwoUnitEquiv f =
      PaperLib.MonoidAlgebra.identityTrace ℚ (Multiplicative (ZMod 2)) (zmodTwoGradedConvEquiv f) :=
  convTrace_eq_identityTrace_of_one zmodTwoι zmodTwoπ zmodTwo_ι_π_self zmodTwo_total
    zmodTwo_subsingleton zmodTwoOneIso zmodTwo_fusion zmodTwo_hη zmodTwo_hε
    (fun g ↦ zmodTwoEndEquivOfRep (zmodTwoSignRep g)) zmodTwo_ι_π_ne zmodTwoUnitEquiv f

/-- On the concrete $C_2$-graded witness, `convTrace zmodTwoUnitEquiv` is a symmetric Frobenius
functional. -/
theorem isSymmetricFrobeniusFunctional_convTrace_zmodTwoGraded :
    (convTrace (B := zmodTwoGradedFrobObj) zmodTwoUnitEquiv).IsSymmetricFrobeniusFunctional :=
  isSymmetricFrobeniusFunctional_convTrace_of_simpleCurrent zmodTwoι zmodTwoπ zmodTwo_ι_π_self
    zmodTwo_total zmodTwo_subsingleton zmodTwoOneIso zmodTwo_fusion one_ne_zero zmodTwo_hη
    zmodTwo_hε (fun g ↦ zmodTwoEndEquivOfRep (zmodTwoSignRep g)) zmodTwo_ι_π_ne zmodTwoUnitEquiv

/-- Nontriviality witness: `FrobConvEnd zmodTwoGradedFrobObj` is a nontrivial commutative
$\mathbb{Q}$-algebra. -/
theorem nontrivial_frobConvEnd_zmodTwoGraded : Nontrivial (FrobConvEnd zmodTwoGradedFrobObj) :=
  zmodTwoGradedConvEquiv.toEquiv.nontrivial

end ZModTwoWitness

end PaperLib.CategoryTheory

end
