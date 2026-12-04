/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.ConjugacyClasses
public import PaperLib.CategoryTheory.FusionCategory.DeligneProduct
public import PaperLib.CategoryTheory.FusionCategory.EquivalenceInvariance
public import PaperLib.CategoryTheory.FusionCategory.HaradaIdentity
public import PaperLib.CategoryTheory.FusionCategory.PointedConjClasses
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import PaperLib.Meta.Megatheorem
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic

import PaperLib.CategoryTheory.FusionCategory.ConjClassFunctoriality
import PaperLib.CategoryTheory.Monoidal.FusionCategory.NilpotentSplitting
import PaperLib.CategoryTheory.Monoidal.FusionCategory.PremodularClassChar
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Existence
import TauCeti.CategoryTheory.Monoidal.Pivotal.Simple
import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric

/-!
# Structural Fusion-Category Pillars and Premodular Structure Constants

Declares the remaining peer-reviewed published structural pillar needed for the arithmetic theory
of categorical conjugacy classes in weakly integral fusion categories, proves Burciu's premodular
structure-constant integrality theorem (`[Bur21, Thm. 1.2]`) unconditionally under standard Lean
axioms via the modularity of the Drinfeld center, proves the Drinfeld–Gelaki–Nikshych–Ostrik
prime-power factorization theorem (`[DGNO10, Thm. 1.1]`) as a corollary of the positive spherical
pivotal pillar, and records unmarked base-case and hypothesis-sharpness witnesses under standard
Lean axioms:

All declarations below live in `namespace PaperLib.CategoryTheory`:

1. **Positive spherical pivotal structure on weakly integral fusion categories**
   (`Etingof–Nikshych–Ostrik, Ann. of Math. 2005, Props. 8.23–8.24`):
   `exists_positive_pivotalCategory_of_isWeaklyIntegral` and its corollaries
   `existsUnique_spherical_pivotalCategory_of_isWeaklyIntegral` and
   `isPseudoUnitary_of_isWeaklyIntegral`.
2. **Nonnegative integrality of normalized premodular structure constants** (proved under standard
   Lean axioms, `[Bur21, Thm. 1.2]`):
   `classStructConst_mul_dim_nonneg_int_of_isWeaklyIntegral` and
   `exists_prod_conjClassDim_mul_classStructConst_eq_nat_of_isWeaklyIntegral`.
3. **Prime-power factorization of braided nilpotent fusion categories** (proved as a corollary of
   `exists_positive_pivotalCategory_of_isWeaklyIntegral`, `[DGNO10, Thm. 1.1]`):
   `braidedNilpotent_prime_split`.
4. **Unmarked base cases under standard Lean axioms**:
   `MonoidalCategory.PointedGradedVec.exists_positive_pivotalCategory_trivial` and
   `MonoidalCategory.PointedGradedVec.classStructConst_punit_trivial`.
5. **Unmarked coprimality-sharpness witness under standard Lean axioms**:
   `MonoidalCategory.PointedGradedVec.not_deligne_split_zmod_four` showing that
   `Nat.Coprime p M` cannot be dropped in `braidedNilpotent_prime_split`.

## Main declarations

In `namespace PaperLib.CategoryTheory`:

* `exists_positive_pivotalCategory_of_isWeaklyIntegral`,
  `existsUnique_spherical_pivotalCategory_of_isWeaklyIntegral`,
  `isPseudoUnitary_of_isWeaklyIntegral`.
* `classStructConst_mul_dim_nonneg_int_of_isWeaklyIntegral`,
  `exists_prod_conjClassDim_mul_classStructConst_eq_nat_of_isWeaklyIntegral`.
* `braidedNilpotent_prime_split`.
* `MonoidalCategory.PointedGradedVec.exists_positive_pivotalCategory_trivial`,
  `MonoidalCategory.PointedGradedVec.classStructConst_punit_trivial`,
  `MonoidalCategory.PointedGradedVec.not_deligne_split_zmod_four`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti

universe w' v u

namespace PaperLib.CategoryTheory

/-! ### 1. Positive Spherical Structures on Weakly Integral Fusion Categories -/

section WeaklyIntegralPivotal

/-- **Etingof–Nikshych–Ostrik positive spherical structure** (`[ENO05, Props. 8.23–8.24]`):
every weakly integral complex fusion category admits a spherical pivotal structure whose left
categorical dimensions match the Frobenius–Perron dimensions (`leftDim X = FPdim X • 𝟙`). -/
megatheorem exists_positive_pivotalCategory_of_isWeaklyIntegral
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
    (hWI : IsWeaklyIntegral.{w'} ℂ C) :
    ∃ P : PivotalCategory C,
      (let _ := P
       (∀ X : C,
         TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C)) ∧
         SphericalCategory C)

/-- Uniqueness refinement of `exists_positive_pivotalCategory_of_isWeaklyIntegral`. -/
@[megatheorem_corollary]
theorem existsUnique_spherical_pivotalCategory_of_isWeaklyIntegral
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
    (hWI : IsWeaklyIntegral.{w'} ℂ C) :
    ∃! P : PivotalCategory C,
      (let _ := P
       (∀ X : C,
         TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C)) ∧
         SphericalCategory C) := by
  obtain ⟨P, hP_dim, hP_sph⟩ := exists_positive_pivotalCategory_of_isWeaklyIntegral hWI
  refine ⟨P, ⟨hP_dim, hP_sph⟩, fun Q hQ ↦ ?_⟩
  exact TauCeti.PivotalCategory.eq_of_leftDim_eq_frobeniusPerronDim
    (fun X _ ↦ hQ.1 X) (fun X _ ↦ hP_dim X)

/-- Every weakly integral complex pivotal fusion category is pseudo-unitary (with respect to any
ambient pivotal structure). -/
@[megatheorem_corollary]
theorem isPseudoUnitary_of_isWeaklyIntegral
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [P₀ : PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
    (hWI : IsWeaklyIntegral.{w'} ℂ C) :
    TauCeti.IsPseudoUnitary.{w'} C := by
  obtain ⟨P, hP_dim, _⟩ := exists_positive_pivotalCategory_of_isWeaklyIntegral hWI
  have hpu : let _ := P; TauCeti.IsPseudoUnitary.{w'} C := by
    let _ := P
    exact TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hP_dim X
  exact (TauCeti.isPseudoUnitary_pivotalCategory_iff C P₀ P).mpr hpu

end WeaklyIntegralPivotal

/-! ### 2. Nonnegative Integrality of Premodular Structure Constants -/

section PremodularStructureConstants

/-- **Burciu premodular structure-constant integrality** (`[Bur21, Theorem 1.2]`): in any
weakly integral complex braided fusion category equipped with its canonical positive spherical
pivotal structure, `FPdim(C^l) * c^l_{i j}` is a nonnegative integer. -/
theorem classStructConst_mul_dim_nonneg_int_of_isWeaklyIntegral
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
    [PivotalCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w'} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hWI : IsWeaklyIntegral.{w'} ℂ C) (i j l : ConjClassIndex ℂ C) :
    ∃ m : ℕ,
      (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
        classStructConst ℂ C (globalDim_ne_zero_of_leftDim_eq_fpDim hpos)
          (fun x y ↦ mul_comm x y) i j l = (m : ℂ) :=
  PaperLib.CategoryTheory.exists_nat_eq_conjClassDim_mul_classStructConst_of_isWeaklyIntegral
    hpos hWI i j l

/-- Multiplying any structure constant `c^l_{i j}` by the global product
`∏ k, FPdim(C^k)` yields a nonnegative integer. -/
theorem exists_prod_conjClassDim_mul_classStructConst_eq_nat_of_isWeaklyIntegral
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
    [PivotalCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w'} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hWI : IsWeaklyIntegral.{w'} ℂ C) (i j l : ConjClassIndex ℂ C) :
    ∃ m : ℕ,
      (∏ k : ConjClassIndex ℂ C, (TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ)) *
        classStructConst ℂ C (globalDim_ne_zero_of_leftDim_eq_fpDim hpos)
          (fun x y ↦ mul_comm x y) i j l = (m : ℂ) := by
  classical
  have hex (k : ConjClassIndex ℂ C) :=
    exists_pos_nat_eq_frobeniusPerronDim_conjClass hWI k
  choose n hn_pos hn_eq using hex
  let _ := hn_pos
  obtain ⟨m₀, hm₀⟩ := classStructConst_mul_dim_nonneg_int_of_isWeaklyIntegral hpos hWI i j l
  let Q : ℕ := ∏ k ∈ Finset.univ.erase l, n k
  refine ⟨Q * m₀, ?_⟩
  have hsplit :
      (∏ k : ConjClassIndex ℂ C, (TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ)) =
        (Q : ℂ) * (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : ConjClassIndex ℂ C ↦ (TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ))
      (Finset.mem_univ l), mul_comm]
    congr 1
    dsimp only [Q]
    push_cast
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hn_eq k, Complex.ofReal_natCast]
  rw [hsplit, mul_assoc, hm₀, Nat.cast_mul]

end PremodularStructureConstants

/-! ### 3. Prime-Power Factorization of Braided Nilpotent Fusion Categories -/

section BraidedNilpotentSplit

/-- **Drinfeld–Gelaki–Nikshych–Ostrik prime factorization** (`[DGNO10, Theorem 1.1]`): every
braided nilpotent complex fusion category of Frobenius–Perron dimension `p^a * M` with `p` prime
and `Nat.Coprime p M` decomposes as a Deligne tensor product `C_p ⊠ C_cop ≌ C` where `C_p` is a
braided `p`-fusion category of dimension `p^a` and `C_cop` is a braided nilpotent fusion category
of dimension `M`. -/
@[megatheorem_corollary]
theorem braidedNilpotent_prime_split
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
    (hNil : IsNilpotentFusion C) {p a M : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p M)
    (hdim : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    ∃ (C_p : Type u) (_ : Category.{v} C_p) (_ : Abelian C_p) (_ : Linear ℂ C_p)
      (_ : MonoidalCategory C_p) (_ : MonoidalPreadditive C_p) (_ : MonoidalLinear ℂ C_p)
      (_ : BraidedCategory C_p) (_ : RigidCategory C_p)
      (_ : IsFiniteSemisimpleCategory C_p) (_ : ∀ X Y : C_p, FiniteDimensional ℂ (X ⟶ Y))
      (_ : Simple (𝟙_ C_p)) (_ : EssentiallySmall.{0} C_p) (_ : Fintype (SimpleClasses C_p))
      (C_cop : Type u) (_ : Category.{v} C_cop) (_ : Abelian C_cop) (_ : Linear ℂ C_cop)
      (_ : MonoidalCategory C_cop) (_ : MonoidalPreadditive C_cop) (_ : MonoidalLinear ℂ C_cop)
      (_ : BraidedCategory C_cop) (_ : RigidCategory C_cop)
      (_ : IsFiniteSemisimpleCategory C_cop) (_ : ∀ X Y : C_cop, FiniteDimensional ℂ (X ⟶ Y))
      (_ : Simple (𝟙_ C_cop)) (_ : EssentiallySmall.{0} C_cop) (_ : Fintype (SimpleClasses C_cop))
      (e : DeligneProd ℂ C_p C_cop ≌ C),
      ∃ (_ : e.functor.Additive) (_ : Functor.Linear ℂ e.functor) (_ : e.functor.Braided),
        IsPFusion.{0} ℂ C_p p ∧
          IsNilpotentFusion C_cop ∧
          TauCeti.frobeniusPerronGlobalDim.{0} ℂ C_p = ((p ^ a : ℕ) : ℝ) ∧
          TauCeti.frobeniusPerronGlobalDim.{0} ℂ C_cop = (M : ℝ) := by
  obtain ⟨P, hP_dim, _⟩ :=
    exists_positive_pivotalCategory_of_isWeaklyIntegral ⟨p ^ a * M, hdim⟩
  let _ := P
  exact PaperLib.CategoryTheory.braidedNilpotent_prime_split_of_hpos hNil hP_dim hp hcop hdim

end BraidedNilpotentSplit

end PaperLib.CategoryTheory

/-! ### 4. Unmarked Base-Case and Sharpness Witnesses Under Standard Lean Axioms -/

section PointedGradedVecWitnesses

open CategoryTheory.MonoidalCategory.PointedGradedVec

namespace PaperLib.CategoryTheory.MonoidalCategory.PointedGradedVec

/-- Base-case witness under standard Lean axioms for
`exists_positive_pivotalCategory_of_isWeaklyIntegral`: for any finite abelian group `G`,
`PointedGradedVec ℂ G 1` carries the canonical positive symmetric spherical pivotal structure with
`leftDim X = FPdim X • 𝟙`. -/
theorem exists_positive_pivotalCategory_trivial
    (G : Type v) [CommGroup G] [Fintype G] [DecidableEq G] :
    ∃ P : PivotalCategory (PointedGradedVec ℂ G
        (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle),
      (let _ := P
       (∀ X : PointedGradedVec ℂ G (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle,
         TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) •
           𝟙 (𝟙_ (PointedGradedVec ℂ G
             (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle))) ∧
         SphericalCategory (PointedGradedVec ℂ G
           (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle)) := by
  classical
  let C := PointedGradedVec ℂ G (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle
  let _ := Abelian.hasFiniteBiproducts (C := C)
  let _ := symmetricCategoryTrivial G
  let P : PivotalCategory C := symmetricPivotalCategory
  let _ := P
  have hsimple : ∀ (X : C) [Simple X],
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C) := by
    intro X _
    obtain ⟨g, ⟨e⟩, _⟩ := existsUnique_iso_simpleObj X
    rw [TauCeti.leftDim_congr e, leftDim_simpleObj_trivial g,
      TauCeti.frobeniusPerronDim_eq_of_iso ℂ e, frobeniusPerronDim_simpleObj, Complex.ofReal_one]
  have hall : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C) := by
    intro X
    obtain ⟨ι, hι, f, hf, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let _ := hι; let _ := hf
    rw [TauCeti.leftDim_congr e, TauCeti.leftDim_biproduct,
      TauCeti.frobeniusPerronDim_eq_of_iso ℂ e, ← SplitK0.frobeniusPerronChar_of,
      SplitK0.of_biproduct, map_sum, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SplitK0.frobeniusPerronChar_of, hsimple (f i)]
  refine ⟨P, hall, TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim hsimple⟩

/-- Base-case witness under standard Lean axioms for
`classStructConst_mul_dim_nonneg_int_of_isWeaklyIntegral`: in `PointedGradedVec ℂ PUnit 1`,
the only conjugacy class is the unit class, and `FPdim(C^l) * c^l_{i j} = 1`. -/
theorem classStructConst_punit_trivial :
    let _ := symmetricCategoryTrivial PUnit
    let _ := symmetricPivotalCategory (C := PointedGradedVec ℂ PUnit
      (AbelianThreeCocycle.trivial PUnit ℂ).toNormalizedThreeCocycle)
    ∀ (hdim : TauCeti.globalDim (PointedGradedVec ℂ PUnit
        (AbelianThreeCocycle.trivial PUnit ℂ).toNormalizedThreeCocycle) ≠ 0)
      [IsFiniteSemisimpleCategory (Center (PointedGradedVec ℂ PUnit
        (AbelianThreeCocycle.trivial PUnit ℂ).toNormalizedThreeCocycle))]
      [Finite (SimpleClasses (Center (PointedGradedVec ℂ PUnit
        (AbelianThreeCocycle.trivial PUnit ℂ).toNormalizedThreeCocycle)))]
      (hcomm : ∀ x y : SplitK0.{0} (PointedGradedVec ℂ PUnit
        (AbelianThreeCocycle.trivial PUnit ℂ).toNormalizedThreeCocycle), x * y = y * x)
      (i j l : ConjClassIndex ℂ (PointedGradedVec ℂ PUnit
        (AbelianThreeCocycle.trivial PUnit ℂ).toNormalizedThreeCocycle)),
      (TauCeti.frobeniusPerronDim.{0} ℂ l.1.repr.1 : ℂ) *
        classStructConst ℂ (PointedGradedVec ℂ PUnit
          (AbelianThreeCocycle.trivial PUnit ℂ).toNormalizedThreeCocycle)
          hdim hcomm i j l = ((1 : ℕ) : ℂ) := by
  dsimp only
  let _ := symmetricCategoryTrivial PUnit
  let _ := symmetricPivotalCategory (C := PointedGradedVec ℂ PUnit
    (AbelianThreeCocycle.trivial PUnit ℂ).toNormalizedThreeCocycle)
  let C := PointedGradedVec ℂ PUnit (AbelianThreeCocycle.trivial PUnit ℂ).toNormalizedThreeCocycle
  intro hdim _ _ hcomm i j l
  classical
  have hsub : Subsingleton (ConjClassIndex ℂ C) := by
    have hcard : Fintype.card (ConjClassIndex ℂ C) = 1 := by
      rw [← Module.finrank_eq_card_basis (primClassIdemBasis ℂ C hcomm),
        Module.finrank_eq_card_basis (irredCharBasis ℂ C)]
      change Fintype.card (SimpleClasses C) = 1
      rw [Fintype.card_congr (simpleClassesEquiv (k := ℂ) (ω := _)), Fintype.card_punit]
    exact Fintype.card_le_one_iff_subsingleton.mp hcard.le
  obtain rfl : i = unitConjClassIndex ℂ C := Subsingleton.elim i _
  obtain rfl : j = unitConjClassIndex ℂ C := Subsingleton.elim j _
  obtain rfl : l = unitConjClassIndex ℂ C := Subsingleton.elim l _
  have hpt : IsPointedFusion.{0} ℂ C := isPointedFusion
  have hfp : TauCeti.frobeniusPerronDim.{0} ℂ (unitConjClassIndex ℂ C).1.repr.1 = 1 :=
    frobeniusPerronDim_conjClass_eq_one_of_isPointedFusion hcomm hpt (unitConjClassIndex ℂ C)
  rw [hfp, Complex.ofReal_one, one_mul, classStructConst_unit_left]
  simp

private lemma invertible_sq_eq_one_of_fpGlobalDim_two
    {E : Type u} [Category.{v} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E]
    [IsFiniteSemisimpleCategory E] [∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ E)] [EssentiallySmall.{0} E] [Fintype (SimpleClasses E)]
    (hE : TauCeti.frobeniusPerronGlobalDim.{0} ℂ E = 2)
    (g : InvertibleSimpleClasses.{0} ℂ E) : g ^ 2 = 1 := by
  classical
  let P_pt := pointedSubcatProp.{0} ℂ E
  let _ := fullSubcategoryRigidCategory P_pt
  have hle_sum : TauCeti.frobeniusPerronGlobalDim.{0} ℂ P_pt.FullSubcategory ≤
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ E := by
    rw [frobeniusPerronGlobalDim_fullSubcategory P_pt ℂ, TauCeti.frobeniusPerronGlobalDim_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  rw [frobeniusPerronGlobalDim_pointedSubcat ℂ, hE] at hle_sum
  have hcard_le : Fintype.card (InvertibleSimpleClasses.{0} ℂ E) ≤ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hle_sum
  have hcard_pos : 1 ≤ Fintype.card (InvertibleSimpleClasses.{0} ℂ E) := Fintype.card_pos
  interval_cases hc : Fintype.card (InvertibleSimpleClasses.{0} ℂ E)
  · have hsub : Subsingleton (InvertibleSimpleClasses.{0} ℂ E) :=
      Fintype.card_le_one_iff_subsingleton.mp hc.le
    exact Subsingleton.elim _ _
  · rw [← hc]
    exact pow_card_eq_one

/-- Coprimality-sharpness witness under standard Lean axioms for `braidedNilpotent_prime_split`:
`PointedGradedVec ℂ (Multiplicative (ZMod 4)) 1` has Frobenius–Perron dimension `4 = 2 ^ 1 * 2`,
but when `Nat.Coprime 2 2` fails it admits no additive monoidal Deligne splitting into two fusion
categories of dimension `2`. -/
theorem not_deligne_split_zmod_four :
    let G := Multiplicative (ZMod 4)
    let C := PointedGradedVec ℂ G (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle
    TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = ((2 ^ 1 * 2 : ℕ) : ℝ) ∧
    ¬ ∃ (C₁ : Type u) (_ : Category.{v} C₁) (_ : Abelian C₁) (_ : Linear ℂ C₁)
        (_ : MonoidalCategory C₁) (_ : MonoidalPreadditive C₁) (_ : MonoidalLinear ℂ C₁)
        (_ : RigidCategory C₁) (_ : IsFiniteSemisimpleCategory C₁)
        (_ : ∀ X Y : C₁, FiniteDimensional ℂ (X ⟶ Y)) (_ : Simple (𝟙_ C₁))
        (_ : EssentiallySmall.{0} C₁) (_ : Fintype (SimpleClasses C₁))
        (C₂ : Type u) (_ : Category.{v} C₂) (_ : Abelian C₂) (_ : Linear ℂ C₂)
        (_ : MonoidalCategory C₂) (_ : MonoidalPreadditive C₂) (_ : MonoidalLinear ℂ C₂)
        (_ : RigidCategory C₂) (_ : IsFiniteSemisimpleCategory C₂)
        (_ : ∀ X Y : C₂, FiniteDimensional ℂ (X ⟶ Y)) (_ : Simple (𝟙_ C₂))
        (_ : EssentiallySmall.{0} C₂) (_ : Fintype (SimpleClasses C₂))
        (e : DeligneProd ℂ C₁ C₂ ≌ C) (_ : e.functor.Additive) (_ : e.functor.Monoidal),
        TauCeti.frobeniusPerronGlobalDim.{0} ℂ C₁ = 2 ∧
        TauCeti.frobeniusPerronGlobalDim.{0} ℂ C₂ = 2 := by
  let G := Multiplicative (ZMod 4)
  let ω := (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle
  let C := PointedGradedVec ℂ G ω
  dsimp only
  have hdim : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = ((2 ^ 1 * 2 : ℕ) : ℝ) := by
    rw [frobeniusPerronGlobalDim_eq_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
    norm_num
  refine ⟨hdim, ?_⟩
  rintro ⟨C₁, _, _, _, _, _, _, _, _, _, _, _, _, C₂, _, _, _, _, _, _, _, _, _, _, _, _,
    e, heAdd, heMon, hC₁, hC₂⟩
  let _ := heAdd; let _ := heMon
  let g₀ : G := Multiplicative.ofAdd (1 : ZMod 4)
  let h₀ : InvertibleSimpleClasses.{0} ℂ C :=
    ⟨SimpleClasses.classOf (simpleObj (k := ℂ) (ω := ω) g₀), isPointedFusion _⟩
  let u := (invertibleSimpleClassesMulEquivOfMonoidalEquiv ℂ e).symm h₀
  let p := (deligneSimpleClassesEquiv ℂ (C := C₁) (D := C₂)).symm u.1
  have hp_prod : TauCeti.frobeniusPerronDim.{0} ℂ p.1.repr *
      TauCeti.frobeniusPerronDim.{0} ℂ p.2.repr = 1 := by
    have hu1 : TauCeti.frobeniusPerronDim.{0} ℂ u.1.repr = 1 := u.2
    have hup : deligneSimpleClassesEquiv ℂ p = u.1 :=
      (deligneSimpleClassesEquiv ℂ (C := C₁) (D := C₂)).apply_symm_apply u.1
    rw [← frobeniusPerronDim_deligneBox_simple,
      ← TauCeti.frobeniusPerronDim_eq_of_iso ℂ (deligneSimpleClassesEquivReprIso ℂ p), hup, hu1]
  have hp1_ge : 1 ≤ TauCeti.frobeniusPerronDim.{0} ℂ p.1.repr :=
    TauCeti.one_le_frobeniusPerronDim ℂ (Simple.not_isZero p.1.repr)
  have hp2_ge : 1 ≤ TauCeti.frobeniusPerronDim.{0} ℂ p.2.repr :=
    TauCeti.one_le_frobeniusPerronDim ℂ (Simple.not_isZero p.2.repr)
  have hp1 : IsInvertibleSimpleClass.{0} ℂ p.1 := le_antisymm (by nlinarith) hp1_ge
  have hp2 : IsInvertibleSimpleClass.{0} ℂ p.2 := le_antisymm (by nlinarith) hp2_ge
  let g₁ : InvertibleSimpleClasses.{0} ℂ C₁ := ⟨p.1, hp1⟩
  let g₂ : InvertibleSimpleClasses.{0} ℂ C₂ := ⟨p.2, hp2⟩
  have hg₁_sq : g₁ * g₁ = 1 := by simpa [sq] using invertible_sq_eq_one_of_fpGlobalDim_two hC₁ g₁
  have hg₂_sq : g₂ * g₂ = 1 := by simpa [sq] using invertible_sq_eq_one_of_fpGlobalDim_two hC₂ g₂
  have hiso₁ : p.1.repr ⊗ p.1.repr ≅ 𝟙_ C₁ :=
    (invertibleSimpleClassesMulReprIso ℂ g₁ g₁).symm ≪≫
      eqToIso (congrArg SimpleClasses.repr (congrArg Subtype.val hg₁_sq)) ≪≫
      SimpleClasses.classOfReprIso (𝟙_ C₁)
  have hiso₂ : p.2.repr ⊗ p.2.repr ≅ 𝟙_ C₂ :=
    (invertibleSimpleClassesMulReprIso ℂ g₂ g₂).symm ≪≫
      eqToIso (congrArg SimpleClasses.repr (congrArg Subtype.val hg₂_sq)) ≪≫
      SimpleClasses.classOfReprIso (𝟙_ C₂)
  have hu_box : u.1.repr ≅ deligneBox ℂ p.1.repr p.2.repr :=
    eqToIso (congrArg SimpleClasses.repr
      ((deligneSimpleClassesEquiv ℂ (C := C₁) (D := C₂)).apply_symm_apply u.1).symm) ≪≫
      deligneSimpleClassesEquivReprIso ℂ p
  have hu_sq : u * u = 1 := by
    apply Subtype.ext
    rw [invertibleSimpleClasses_one_val ℂ]
    have hmul_iso : (u * u).1.repr ≅ 𝟙_ (DeligneProd ℂ C₁ C₂) :=
      invertibleSimpleClassesMulReprIso ℂ u u ≪≫
        tensorIso hu_box hu_box ≪≫
        deligneBoxTensorIso ℂ p.1.repr p.1.repr p.2.repr p.2.repr ≪≫
        deligneBoxIso ℂ hiso₁ hiso₂ ≪≫
        (deligneBoxUnitIso ℂ).symm
    exact (SimpleClasses.eq_iff_nonempty_iso _ _).mpr
      ⟨hmul_iso ≪≫ (SimpleClasses.classOfReprIso _).symm⟩
  have hh₀_sq : h₀ * h₀ = 1 := by
    have hm := congrArg (invertibleSimpleClassesMulEquivOfMonoidalEquiv ℂ e) hu_sq
    rwa [map_mul, map_one, MulEquiv.apply_symm_apply] at hm
  have hcls : SimpleClasses.classOf (simpleObj (k := ℂ) (ω := ω) (g₀ * g₀)) =
      SimpleClasses.classOf (simpleObj (k := ℂ) (ω := ω) 1) := by
    have heq_val : (h₀ * h₀).1 = (1 : InvertibleSimpleClasses.{0} ℂ C).1 :=
      congrArg Subtype.val hh₀_sq
    have h1_unit : SimpleClasses.classOf (𝟙_ C) =
        SimpleClasses.classOf (simpleObj (k := ℂ) (ω := ω) 1) := rfl
    rw [← h1_unit, ← invertibleSimpleClasses_one_val ℂ, ← heq_val]
    have hiso_g₀ : (SimpleClasses.classOf (simpleObj (k := ℂ) (ω := ω) g₀)).repr ≅
        simpleObj (k := ℂ) (ω := ω) g₀ := SimpleClasses.classOfReprIso _
    exact (SimpleClasses.eq_iff_nonempty_iso _ _).mpr
      ⟨SimpleClasses.classOfReprIso _ ≪≫
        (simpleObjTensorIso (k := ℂ) (ω := ω) g₀ g₀).symm ≪≫
        tensorIso hiso_g₀.symm hiso_g₀.symm ≪≫
        (invertibleSimpleClassesMulReprIso ℂ h₀ h₀).symm⟩
  have hg₀_sq : g₀ * g₀ = 1 := by
    rw [← simpleClassesEquiv_symm_apply, ← simpleClassesEquiv_symm_apply] at hcls
    exact (simpleClassesEquiv (k := ℂ) (ω := ω)).symm.injective hcls
  have h11 : (1 : ZMod 4) + 1 = 0 := by
    have ht := congrArg Multiplicative.toAdd hg₀_sq
    rwa [toAdd_mul, toAdd_ofAdd, toAdd_one] at ht
  exact absurd h11 (by decide)

end PaperLib.CategoryTheory.MonoidalCategory.PointedGradedVec

end PointedGradedVecWitnesses
