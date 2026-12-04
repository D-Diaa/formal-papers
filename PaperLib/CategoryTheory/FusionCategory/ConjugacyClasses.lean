module

public import PaperLib.CategoryTheory.FusionCategory.AdjointAlgebra
public import PaperLib.CategoryTheory.FusionCategory.CenterAdjunction
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Existence
import TauCeti.CategoryTheory.Monoidal.Pivotal.Simple
import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
import TauCeti.CategoryTheory.Semisimple.Biproduct
import TauCeti.CategoryTheory.Semisimple.DualBasis
import TauCeti.CategoryTheory.Semisimple.Equivalence
import TauCeti.CategoryTheory.Semisimple.Finrank
import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# Categorical Conjugacy Classes, Class Sums, and Shimizu Orthogonality

Cohen–Westreich / Shimizu categorical conjugacy classes for fusion categories with commutative
Grothendieck ring (`∀ x y : SplitK0 C, x * y = y * x`):
1. `ConjClassIndex k C`, multiplicity-free decomposition `adjointCenterObjIso`, primitive
   orthogonal idempotents `primClassIdem`, and central characters `classFuncChar`.
2. Inverse Fourier class sums `conjClassSum` in `CentralElements k C`, dual-basis pairing,
   Shimizu second orthogonality, ENO divisibility `FPdim(F(C^j)) ∣ FPdim(C)` for pseudo-unitary
   categories, and structure constant denominator integrality (`classStructConst`).

## Main declarations

* `CategoryTheory.ConjClassIndex`, `CategoryTheory.unitConjClassIndex`,
  `CategoryTheory.adjointCenterObjIso`, `CategoryTheory.primClassIdem`,
  `CategoryTheory.primClassIdemBasis`, `CategoryTheory.classFuncChar`,
  `CategoryTheory.existsUnique_conjClassIndex_of_algHom`,
  `CategoryTheory.classFuncChar_dual_irredChar`,
  `CategoryTheory.classFuncChar_unitConjClassIndex_irredChar`.
* `CategoryTheory.conjClassSum`, `CategoryTheory.conjClassSumBasis`,
  `CategoryTheory.scaledIntegral_eq_sum_conjClassSum`,
  `CategoryTheory.canonicalPairing_primClassIdem_conjClassSum`,
  `CategoryTheory.centralElementChar_conjClassSum`, `CategoryTheory.primClassIdem_eq_sum_irredChar`,
  `CategoryTheory.shimizu_second_orthogonality`,
  `CategoryTheory.exists_pos_nat_eq_frobeniusPerronDim_conjClass`,
  `CategoryTheory.frobeniusPerronGlobalDim_div_conjClass_eq_sum_norm_sq`,
  `CategoryTheory.frobeniusPerronDim_conjClass_dvd_frobeniusPerronGlobalDim`,
  `CategoryTheory.classStructConst`, `CategoryTheory.conjClassSum_mul`,
  `CategoryTheory.isIntegral_conjClass_classStructConst_eigenvalue`.
-/

public section

noncomputable section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject ComplexConjugate

universe w w' v u

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### 1. Conjugacy Class Indices and Primitive Idempotents -/

section ConjClassIndexDefs

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [LeftRigidCategory C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)]

/-- A **categorical conjugacy class index** of `C`: a simple isomorphism class `Z` of `Center C`
that admits a nonzero morphism into `adjointCenterObj k C`. -/
abbrev ConjClassIndex :=
  { Z : SimpleClasses (Center C) // ¬ Subsingleton (Z.repr ⟶ adjointCenterObj k C) }

/-- Underlying simple isomorphism class in `Center C` of a conjugacy class index. -/
def conjClassObj (j : ConjClassIndex k C) : SimpleClasses (Center C) := j.1

/-- Defining formula for `conjClassObj`. -/
theorem conjClassObj_def (j : ConjClassIndex k C) : conjClassObj k C j = j.1 := (rfl)

/-- `conjClassObj` is injective. -/
theorem conjClassObj_injective : Function.Injective (conjClassObj k C) := Subtype.val_injective

instance instFiniteConjClassIndex [Finite (SimpleClasses (Center C))] :
    Finite (ConjClassIndex k C) :=
  Subtype.finite

instance instFintypeConjClassIndex [Finite (SimpleClasses (Center C))] :
    Fintype (ConjClassIndex k C) :=
  Fintype.ofFinite _

/-- Simple classes `Z` with `Subsingleton (Z.repr ⟶ adjointCenterObj k C)` have multiplicity `0`
in `adjointCenterObj k C`. -/
theorem simpleMultiplicities_adjointCenterObj_eq_zero [IsFiniteSemisimpleCategory (Center C)]
    {Z : SimpleClasses (Center C)} (hZ : Subsingleton (Z.repr ⟶ adjointCenterObj k C)) :
    simpleMultiplicities (adjointCenterObj k C) Z = 0 := by
  rw [← SimpleClasses.classOf_repr Z,
    ← TauCeti.finrank_hom_simple_eq_simpleMultiplicities (k := k)]
  exact Module.finrank_zero_of_subsingleton

end ConjClassIndexDefs

section UnitConjClassIndex

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]

/-- The **unit conjugacy class index** `j₀ = [𝟙_ (Center C)]` in `ConjClassIndex k C`. -/
def unitConjClassIndex : ConjClassIndex k C :=
  ⟨SimpleClasses.classOf (𝟙_ (Center C)), fun hsub ↦ by
    let e₀ := SimpleClasses.classOfReprIso (𝟙_ (Center C))
    let η₁ : 𝟙_ (Center C) ⟶ adjointCenterObj k C :=
      (Center.forgetInductionAdj k C).unit.app (𝟙_ (Center C))
    have h1 : e₀.hom ≫ η₁ = 0 := @Subsingleton.elim _ hsub _ _
    have h2 : η₁ = 0 := by
      have h3 := congrArg (e₀.inv ≫ ·) h1
      rw [← Category.assoc, e₀.inv_hom_id, Category.id_comp, comp_zero] at h3
      exact h3
    have htri : η₁.f ≫ Center.inductionCounitApp (𝟙_ C) = 𝟙 (𝟙_ C) :=
      (congrArg (η₁.f ≫ ·) (Center.forgetInductionAdj_counit_app k (𝟙_ C))).symm.trans
        ((Center.forgetInductionAdj k C).left_triangle_components (𝟙_ (Center C)))
    have h2f : η₁.f = 0 := congrArg Center.Hom.f h2
    have h01 : (0 : 𝟙_ C ⟶ 𝟙_ C) = 𝟙 (𝟙_ C) :=
      (zero_comp (f := Center.inductionCounitApp (𝟙_ C))).symm.trans
        ((congrArg (· ≫ Center.inductionCounitApp (𝟙_ C)) h2f.symm).trans htri)
    exact CategoryTheory.id_ne_zero (𝟙_ C) h01.symm⟩

@[simp] theorem unitConjClassIndex_val :
    (unitConjClassIndex k C).1 = SimpleClasses.classOf (𝟙_ (Center C)) := (rfl)

instance instNonemptyConjClassIndex : Nonempty (ConjClassIndex k C) :=
  ⟨unitConjClassIndex k C⟩

end UnitConjClassIndex

section MultiplicityFree

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w'} C] [IsFiniteSemisimpleCategory (Center C)]
  (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)

include hcomm

/-- When `SplitK0 C` is commutative, `End (adjointCenterObj k C)` is commutative, so every
simple object `Z.repr` of `Center C` occurs in `adjointCenterObj k C` with multiplicity `≤ 1`. -/
theorem finrank_hom_simple_adjointCenterObj_le_one (Z : SimpleClasses (Center C)) :
    Module.finrank k (Z.repr ⟶ adjointCenterObj k C) ≤ 1 := by
  let R := adjointCenterObj k C
  by_contra hlt
  have hge : 2 ≤ Module.finrank k (Z.repr ⟶ R) := Nat.lt_of_not_ge hlt
  let b := Module.finBasis k (Z.repr ⟶ R)
  have hlt0 : 0 < Module.finrank k (Z.repr ⟶ R) := by omega
  have hlt1 : 1 < Module.finrank k (Z.repr ⟶ R) := by omega
  let i0 : Fin (Module.finrank k (Z.repr ⟶ R)) := ⟨0, hlt0⟩
  let i1 : Fin (Module.finrank k (Z.repr ⟶ R)) := ⟨1, hlt1⟩
  have hne : i0 ≠ i1 := by simp [i0, i1]
  let φ0 : End R := End.of (b.homDual i0 ≫ b i0)
  let φ1 : End R := End.of (b.homDual i1 ≫ b i0)
  have hmul : φ0 * φ1 = φ1 * φ0 := by
    obtain ⟨f0, hf0⟩ := (classFunctionsAlgEquivEnd k C).surjective φ0
    obtain ⟨f1, hf1⟩ := (classFunctionsAlgEquivEnd k C).surjective φ1
    rw [← hf0, ← hf1, ← map_mul, ← map_mul, mul_comm_of_comm_splitK0 k C hcomm]
  have hcomp : b i1 ≫ (φ0 * φ1).asHom = b i1 ≫ (φ1 * φ0).asHom :=
    congrArg (fun x : End R ↦ b i1 ≫ x.asHom) hmul
  simp only [End.mul_asHom, φ0, φ1] at hcomp
  simp only [← Category.assoc, b.apply_comp_homDual, hne.symm, ↓reduceIte,
    Category.id_comp, zero_comp] at hcomp
  exact b.ne_zero i0 hcomp

/-- For every conjugacy class index `j`,
`Module.finrank k (j.1.repr ⟶ adjointCenterObj k C) = 1`. -/
theorem finrank_hom_simple_adjointCenterObj_eq_one (j : ConjClassIndex k C) :
    Module.finrank k (j.1.repr ⟶ adjointCenterObj k C) = 1 := by
  have hle := finrank_hom_simple_adjointCenterObj_le_one k C hcomm j.1
  have _ : Nontrivial (j.1.repr ⟶ adjointCenterObj k C) :=
    not_subsingleton_iff_nontrivial.mp j.2
  have hpos : 0 < Module.finrank k (j.1.repr ⟶ adjointCenterObj k C) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact exists_ne (0 : j.1.repr ⟶ adjointCenterObj k C)
  omega

/-- The multiplicity of any simple class `Z` of `Center C` in `adjointCenterObj k C` is at
most `1`. -/
theorem simpleMultiplicities_adjointCenterObj_le_one (Z : SimpleClasses (Center C)) :
    simpleMultiplicities (adjointCenterObj k C) Z ≤ 1 := by
  rw [← SimpleClasses.classOf_repr Z,
    ← TauCeti.finrank_hom_simple_eq_simpleMultiplicities (k := k)]
  exact finrank_hom_simple_adjointCenterObj_le_one k C hcomm Z

/-- Every conjugacy class index `j` occurs with multiplicity `1` in `adjointCenterObj k C`. -/
theorem simpleMultiplicities_adjointCenterObj_of_conjClass (j : ConjClassIndex k C) :
    simpleMultiplicities (adjointCenterObj k C) j.1 = 1 := by
  rw [← SimpleClasses.classOf_repr j.1,
    ← TauCeti.finrank_hom_simple_eq_simpleMultiplicities (k := k)]
  exact finrank_hom_simple_adjointCenterObj_eq_one k C hcomm j

end MultiplicityFree

section ConjClassIdempotents

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w'} C] [IsFiniteSemisimpleCategory (Center C)]
  [Finite (SimpleClasses (Center C))] (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)

include hcomm

/-- Multiplicity-free biproduct decomposition `adjointCenterObj k C ≅ ⨁ j, j.1.repr`. -/
def adjointCenterObjIso :
    adjointCenterObj k C ≅ ⨁ fun j : ConjClassIndex k C ↦ j.1.repr := by
  classical
  have hnonempty :
      Nonempty (adjointCenterObj k C ≅ ⨁ fun j : ConjClassIndex k C ↦ j.1.repr) := by
    rw [TauCeti.nonempty_iso_iff_simpleMultiplicities_eq]
    ext Z
    rw [TauCeti.simpleMultiplicities_biproduct, Finsupp.finsetSum_apply]
    simp only [TauCeti.simpleMultiplicities_simple, SimpleClasses.classOf_repr,
      Finsupp.single_apply]
    by_cases hZ : Subsingleton (Z.repr ⟶ adjointCenterObj k C)
    · rw [simpleMultiplicities_adjointCenterObj_eq_zero k C hZ]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hZ) j.2
    · let j₀ : ConjClassIndex k C := ⟨Z, hZ⟩
      rw [simpleMultiplicities_adjointCenterObj_of_conjClass k C hcomm j₀]
      symm
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hjj₀
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hjj₀
      · simp
  exact hnonempty.some

private def primClassProjEnd (j : ConjClassIndex k C) : End (adjointCenterObj k C) :=
  let e := adjointCenterObjIso k C hcomm
  End.of (e.hom ≫ biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) j ≫
    biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) j ≫ e.inv)

/-- The **primitive central idempotent** `F_j ∈ ClassFunctions k C` corresponding to the
conjugacy class index `j : ConjClassIndex k C`. -/
def primClassIdem (j : ConjClassIndex k C) : ClassFunctions k C :=
  (classFunctionsAlgEquivEnd k C).symm (primClassProjEnd k C hcomm j)

private theorem classFunctionsAlgEquivEnd_primClassIdem_asHom (j : ConjClassIndex k C) :
    (classFunctionsAlgEquivEnd k C (primClassIdem k C hcomm j)).asHom =
      (adjointCenterObjIso k C hcomm).hom ≫
        biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) j ≫
        biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) j ≫
        (adjointCenterObjIso k C hcomm).inv := by
  rw [primClassIdem, (classFunctionsAlgEquivEnd k C).apply_symm_apply]
  rfl

/-- Orthogonality of primitive conjugacy class idempotents: `F_i * F_j = δ_{i, j} F_i`. -/
theorem primClassIdem_mul [DecidableEq (ConjClassIndex k C)] (i j : ConjClassIndex k C) :
    primClassIdem k C hcomm i * primClassIdem k C hcomm j =
      if i = j then primClassIdem k C hcomm i else 0 := by
  classical
  apply (classFunctionsAlgEquivEnd k C).injective
  rw [map_mul]
  ext : 1
  rw [End.mul_asHom, classFunctionsAlgEquivEnd_primClassIdem_asHom,
    classFunctionsAlgEquivEnd_primClassIdem_asHom]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, classFunctionsAlgEquivEnd_primClassIdem_asHom,
      Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc]
  · simp only [hij, ↓reduceIte, map_zero, End.zero_asHom, Category.assoc, Iso.inv_hom_id_assoc,
      biproduct.ι_π_ne_assoc _ (Ne.symm hij), zero_comp, comp_zero]

/-- Every primitive conjugacy class idempotent `primClassIdem k C hcomm j` is nonzero. -/
theorem primClassIdem_ne_zero (j : ConjClassIndex k C) :
    primClassIdem k C hcomm j ≠ 0 := by
  intro h0
  let e := adjointCenterObjIso k C hcomm
  have h1 := congrArg (fun f : ClassFunctions k C ↦
    biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) j ≫
      e.inv ≫ (classFunctionsAlgEquivEnd k C f).asHom ≫ e.hom ≫
      biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) j) h0
  rw [classFunctionsAlgEquivEnd_primClassIdem_asHom] at h1
  simp only [e, Category.assoc, Iso.inv_hom_id_assoc,
    biproduct.ι_π_self, Category.comp_id, map_zero, End.zero_asHom,
    zero_comp, comp_zero] at h1
  exact CategoryTheory.id_ne_zero j.1.repr h1

/-- The primitive conjugacy class idempotents sum to `1` in `ClassFunctions k C`. -/
theorem sum_primClassIdem_eq_one :
    ∑ j : ConjClassIndex k C, primClassIdem k C hcomm j = 1 := by
  apply (classFunctionsAlgEquivEnd k C).injective
  rw [map_sum, map_one]
  ext : 1
  rw [End.sum_asHom, End.one_asHom]
  let fM : ConjClassIndex k C → Center C := fun i ↦ i.1.repr
  let e := adjointCenterObjIso k C hcomm
  calc ∑ j : ConjClassIndex k C, (classFunctionsAlgEquivEnd k C (primClassIdem k C hcomm j)).asHom
      = ∑ j : ConjClassIndex k C, e.hom ≫ biproduct.π fM j ≫ biproduct.ι fM j ≫ e.inv :=
        Finset.sum_congr rfl fun j _ ↦ classFunctionsAlgEquivEnd_primClassIdem_asHom k C hcomm j
    _ = e.hom ≫ (∑ j : ConjClassIndex k C, biproduct.π fM j ≫ biproduct.ι fM j) ≫ e.inv := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 (adjointCenterObj k C) := by
        rw [biproduct.total, Category.id_comp, e.hom_inv_id]

/-- The primitive conjugacy class idempotents form a `k`-basis of `ClassFunctions k C`. -/
def primClassIdemBasis : Module.Basis (ConjClassIndex k C) k (ClassFunctions k C) :=
  Module.Basis.mk (v := primClassIdem k C hcomm)
    (by
      classical
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hmul := congrArg (· * primClassIdem k C hcomm j) hc
      rw [Finset.sum_mul, zero_mul, Finset.sum_eq_single j] at hmul
      · rw [smul_mul_assoc, primClassIdem_mul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hmul
        exact (smul_eq_zero.mp hmul).resolve_right (primClassIdem_ne_zero k C hcomm j)
      · intro i _ hij
        rw [smul_mul_assoc, primClassIdem_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          smul_zero]
      · simp)
    (by
      classical
      rintro f -
      let fM : ConjClassIndex k C → Center C := fun i ↦ i.1.repr
      let e := adjointCenterObjIso k C hcomm
      let φ : (⨁ fM) ⟶ (⨁ fM) := e.inv ≫ (classFunctionsAlgEquivEnd k C f).asHom ≫ e.hom
      let c (j : ConjClassIndex k C) : k :=
        endAlgEquivOfSimple k (fM j) (End.of (biproduct.ι fM j ≫ φ ≫ biproduct.π fM j))
      have hφ : φ = ∑ j : ConjClassIndex k C, c j • (biproduct.π fM j ≫ biproduct.ι fM j) := by
        refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun l ↦ ?_
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
          Linear.smul_comp, Category.assoc]
        rw [Finset.sum_eq_single i]
        · by_cases hil : i = l
          · subst hil
            rw [biproduct.ι_π_self_assoc, biproduct.ι_π_self]
            have hsc := (endAlgEquivOfSimple_smul_id (k := k)
              (End.of (biproduct.ι fM i ≫ φ ≫ biproduct.π fM i))).symm
            change biproduct.ι fM i ≫ φ ≫ biproduct.π fM i = c i • 𝟙 (fM i) at hsc
            simpa [smul_smul, mul_one] using hsc
          · rw [biproduct.ι_π_self_assoc, biproduct.ι_π_ne _ hil, smul_zero]
            exact (SimpleClasses.homOrthogonal_repr (D := Center C)
              (fun h ↦ hil (Subtype.ext h))).elim _ 0
        · intro j _ hji
          rw [biproduct.ι_π_ne_assoc _ (Ne.symm hji), zero_comp, smul_zero]
        · simp
      have hf : f = ∑ j : ConjClassIndex k C, c j • primClassIdem k C hcomm j := by
        apply (classFunctionsAlgEquivEnd k C).injective
        rw [map_sum]
        ext : 1
        have hconj : (classFunctionsAlgEquivEnd k C f).asHom = e.hom ≫ φ ≫ e.inv := by
          dsimp only [φ]
          rw [← Category.assoc, e.hom_inv_id_assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
        rw [hconj, hφ, End.sum_asHom]
        simp_rw [map_smul, End.smul_asHom, classFunctionsAlgEquivEnd_primClassIdem_asHom]
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
          Linear.smul_comp, Category.assoc]
        rfl
      exact hf ▸ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

@[simp] theorem primClassIdemBasis_apply (j : ConjClassIndex k C) :
    primClassIdemBasis k C hcomm j = primClassIdem k C hcomm j := by
  unfold primClassIdemBasis; apply Module.Basis.mk_apply

omit [PivotalCategory C] [EssentiallySmall.{w'} C] [IsFiniteSemisimpleCategory (Center C)]
  [Finite (SimpleClasses (Center C))] hcomm in
private def classFunctionsMulBilin :
    ClassFunctions k C →ₗ[k] ClassFunctions k C →ₗ[k] ClassFunctions k C :=
  LinearMap.mk₂ k (· * ·)
    (fun a b c ↦ add_mul a b c) (fun r a b ↦ Algebra.smul_mul_assoc r a b)
    (fun a b c ↦ mul_add a b c) (fun r a b ↦ Algebra.mul_smul_comm r a b)

private theorem primClassIdemBasis_equivFun_one :
    (primClassIdemBasis k C hcomm).equivFun 1 = 1 := by
  classical
  ext j
  have h1 : (1 : ClassFunctions k C) =
      ∑ i : ConjClassIndex k C, primClassIdemBasis k C hcomm i := by
    simp only [primClassIdemBasis_apply, sum_primClassIdem_eq_one]
  rw [h1, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp only [Module.Basis.equivFun_self, ↓reduceIte, Pi.one_apply]
  · intro i _ hij
    simp only [Module.Basis.equivFun_self, hij, ↓reduceIte]
  · simp

private theorem primClassIdemBasis_equivFun_mul (a b : ClassFunctions k C) :
    (primClassIdemBasis k C hcomm).equivFun (a * b) =
      (primClassIdemBasis k C hcomm).equivFun a * (primClassIdemBasis k C hcomm).equivFun b := by
  classical
  let bCF := primClassIdemBasis k C hcomm
  let e := bCF.equivFun.toLinearMap
  have hbilin : LinearMap.compr₂ (classFunctionsMulBilin k C) e =
      LinearMap.compl₁₂ (LinearMap.mul k (ConjClassIndex k C → k)) e e := by
    refine bCF.ext fun i ↦ bCF.ext fun j ↦ ?_
    ext l
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    simp only [e, LinearEquiv.coe_coe, Module.Basis.equivFun_self, Pi.mul_apply,
      classFunctionsMulBilin, LinearMap.mk₂_apply]
    rw [primClassIdemBasis_apply, primClassIdemBasis_apply, primClassIdem_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← primClassIdemBasis_apply k C hcomm i, bCF,
        Module.Basis.equivFun_self]
      split_ifs <;> simp
    · simp only [hij, ↓reduceIte, map_zero, Pi.zero_apply]
      split_ifs with h1 h2
      · exact False.elim (hij (h1.trans h2.symm))
      · exact (mul_zero _).symm
      · exact (zero_mul _).symm
      · exact (zero_mul _).symm
  exact LinearMap.congr_fun (LinearMap.congr_fun hbilin a) b

/-- Coordinate `k`-algebra isomorphism `ClassFunctions k C ≃ₐ[k] (ConjClassIndex k C → k)`. -/
def classFunctionsAlgEquivPi : ClassFunctions k C ≃ₐ[k] (ConjClassIndex k C → k) :=
  AlgEquiv.ofLinearEquiv (primClassIdemBasis k C hcomm).equivFun
    (primClassIdemBasis_equivFun_one k C hcomm)
    (primClassIdemBasis_equivFun_mul k C hcomm)

/-- The `j`-th **class-function central character** `μ_j : ClassFunctions k C →ₐ[k] k`. -/
def classFuncChar (j : ConjClassIndex k C) : ClassFunctions k C →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : ConjClassIndex k C ↦ k) j).comp
    (classFunctionsAlgEquivPi k C hcomm).toAlgHom

@[simp] theorem classFuncChar_primClassIdem [DecidableEq (ConjClassIndex k C)]
    (j i : ConjClassIndex k C) :
    classFuncChar k C hcomm j (primClassIdem k C hcomm i) = if i = j then 1 else 0 := by
  change (primClassIdemBasis k C hcomm).equivFun (primClassIdem k C hcomm i) j = _
  rw [← primClassIdemBasis_apply k C hcomm i, Module.Basis.equivFun_self]

/-- Expansion of any class function `f` in the primitive idempotent basis `{primClassIdem j}`. -/
theorem eq_sum_classFuncChar_smul_primClassIdem (f : ClassFunctions k C) :
    f = ∑ j : ConjClassIndex k C, classFuncChar k C hcomm j f • primClassIdem k C hcomm j := by
  simpa [classFuncChar, classFunctionsAlgEquivPi] using
    ((primClassIdemBasis k C hcomm).sum_equivFun f).symm

/-- Multiplying `f` by `primClassIdem j` scales `primClassIdem j` by `classFuncChar j f`. -/
theorem mul_primClassIdem (f : ClassFunctions k C) (j : ConjClassIndex k C) :
    f * primClassIdem k C hcomm j =
      classFuncChar k C hcomm j f • primClassIdem k C hcomm j := by
  classical
  conv_lhs => rw [eq_sum_classFuncChar_smul_primClassIdem k C hcomm f]
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [smul_mul_assoc, primClassIdem_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro i _ hij
    rw [smul_mul_assoc, primClassIdem_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hij, smul_zero]
  · simp

/-- Eigenvalue action of `(classFunctionsAlgEquivEnd k C f).asHom` on any morphism
`u : j.1.repr ⟶ adjointCenterObj k C`. -/
theorem comp_classFunctionsAlgEquivEnd_asHom (f : ClassFunctions k C) (j : ConjClassIndex k C)
    (u : j.1.repr ⟶ adjointCenterObj k C) :
    u ≫ (classFunctionsAlgEquivEnd k C f).asHom = classFuncChar k C hcomm j f • u := by
  classical
  conv_lhs => rw [eq_sum_classFuncChar_smul_primClassIdem k C hcomm f]
  rw [map_sum, End.sum_asHom, Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp_rw [map_smul, End.smul_asHom, Linear.comp_smul,
      classFunctionsAlgEquivEnd_primClassIdem_asHom]
    congr 1
    let e := adjointCenterObjIso k C hcomm
    have hu : u ≫ e.hom =
        (u ≫ e.hom ≫ biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) j) ≫
          biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) j := by
      calc u ≫ e.hom
          = u ≫ e.hom ≫ ∑ i : ConjClassIndex k C,
              biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) i ≫
                biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) i := by
            rw [biproduct.total, Category.comp_id]
        _ = ∑ i : ConjClassIndex k C,
              (u ≫ e.hom ≫ biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) i) ≫
                biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) i := by
            simp only [Preadditive.comp_sum, Category.assoc]
        _ = (u ≫ e.hom ≫ biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) j) ≫
              biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) j := by
            rw [Finset.sum_eq_single j]
            · intro i _ hij
              have h0 : u ≫ e.hom ≫ biproduct.π (fun m : ConjClassIndex k C ↦ m.1.repr) i = 0 :=
                (SimpleClasses.homOrthogonal_repr (D := Center C)
                  fun h ↦ hij (Subtype.ext h.symm)).elim _ 0
              rw [h0, zero_comp]
            · simp
    calc u ≫ e.hom ≫ biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) j ≫
          biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) j ≫ e.inv
        = ((u ≫ e.hom ≫ biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) j) ≫
            biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) j) ≫ e.inv := by
          simp only [Category.assoc]
      _ = (u ≫ e.hom) ≫ e.inv := by rw [← hu]
      _ = u := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro i _ hij
    simp only [map_smul, End.smul_asHom, Linear.comp_smul,
      classFunctionsAlgEquivEnd_primClassIdem_asHom]
    let e := adjointCenterObjIso k C hcomm
    have h0 : u ≫ e.hom ≫ biproduct.π (fun m : ConjClassIndex k C ↦ m.1.repr) i = 0 :=
      (SimpleClasses.homOrthogonal_repr (D := Center C)
        fun h ↦ hij (Subtype.ext h.symm)).elim _ 0
    have h0' : u ≫ e.hom ≫ biproduct.π (fun m : ConjClassIndex k C ↦ m.1.repr) i ≫
        biproduct.ι (fun m : ConjClassIndex k C ↦ m.1.repr) i ≫ e.inv = 0 := by
      rw [← Category.assoc _ _ (biproduct.ι _ i ≫ e.inv),
        ← Category.assoc _ (e.hom ≫ _), ← Category.assoc u e.hom, Category.assoc u, h0, zero_comp]
    rw [h0', smul_zero]
  · simp

/-- The left pivotal trace of `(classFunctionsAlgEquivEnd k C (primClassIdem j)).asHom`
on `adjointObj C` equals `TauCeti.leftDim j.1.repr.1`. -/
theorem leftTrace_classFunctionsAlgEquivEnd_primClassIdem (j : ConjClassIndex k C) :
    TauCeti.leftTrace
        (classFunctionsAlgEquivEnd k C (primClassIdem k C hcomm j)).asHom.f =
      TauCeti.leftDim j.1.repr.1 := by
  have htr : TauCeti.leftTrace
      (classFunctionsAlgEquivEnd k C (primClassIdem k C hcomm j)).asHom =
      TauCeti.leftDim j.1.repr := by
    rw [classFunctionsAlgEquivEnd_primClassIdem_asHom]
    let e := adjointCenterObjIso k C hcomm
    let ιj := biproduct.ι (fun i : ConjClassIndex k C ↦ i.1.repr) j
    let πj := biproduct.π (fun i : ConjClassIndex k C ↦ i.1.repr) j
    calc TauCeti.leftTrace (e.hom ≫ πj ≫ ιj ≫ e.inv)
        = TauCeti.leftTrace ((πj ≫ ιj ≫ e.inv) ≫ e.hom) := TauCeti.leftTrace_comm _ _
      _ = TauCeti.leftTrace (πj ≫ ιj) := by
          rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
      _ = TauCeti.leftTrace (ιj ≫ πj) := TauCeti.leftTrace_comm _ _
      _ = TauCeti.leftTrace (𝟙 j.1.repr) := by simp [ιj, πj]
      _ = TauCeti.leftDim j.1.repr := TauCeti.leftTrace_id _
  exact (Center.leftTrace_f _).symm.trans ((congrArg Center.Hom.f htr).trans (Center.leftDim_f _))

/-- Every `k`-algebra homomorphism `ClassFunctions k C →ₐ[k] k` is uniquely of the form
`classFuncChar k C hcomm j`. -/
theorem existsUnique_conjClassIndex_of_algHom (φ : ClassFunctions k C →ₐ[k] k) :
    ∃! j : ConjClassIndex k C, φ = classFuncChar k C hcomm j := by
  classical
  have hsum : ∑ j : ConjClassIndex k C, φ (primClassIdem k C hcomm j) = 1 := by
    rw [← map_sum, sum_primClassIdem_eq_one, map_one]
  obtain ⟨j, _, hj⟩ : ∃ j ∈ (Finset.univ : Finset (ConjClassIndex k C)),
      φ (primClassIdem k C hcomm j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ j : ConjClassIndex k C, φ (primClassIdem k C hcomm j) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hall x hx
    exact one_ne_zero (hsum.symm.trans h0)
  have hj1 : φ (primClassIdem k C hcomm j) = 1 := by
    have hsq := congrArg φ (primClassIdem_mul k C hcomm j j)
    rw [map_mul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hsq
    exact mul_left_cancel₀ hj (by simpa [mul_one] using hsq)
  have hchar : φ = classFuncChar k C hcomm j := by
    apply AlgHom.toLinearMap_injective
    refine (primClassIdemBasis k C hcomm).ext fun i ↦ ?_
    simp only [AlgHom.toLinearMap_apply, primClassIdemBasis_apply, classFuncChar_primClassIdem]
    by_cases hij : i = j
    · subst hij; simp [hj1]
    · have h0 := congrArg φ (primClassIdem_mul k C hcomm j i)
      rw [map_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij)),
        map_zero, hj1, one_mul] at h0
      simp [hij, h0]
  refine ⟨j, hchar, ?_⟩
  rintro j' hj'
  have hval := congrArg (fun ψ : ClassFunctions k C →ₐ[k] k ↦ ψ (primClassIdem k C hcomm j))
    (hchar.symm.trans hj')
  simp only [classFuncChar_primClassIdem, ↓reduceIte] at hval
  by_contra hne
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hne))] at hval
  exact one_ne_zero hval

/-- Pairing `classFuncChar` with the unit conjugacy class index recovers `canonicalPairing _ 1`. -/
theorem classFuncChar_unitConjClassIndex_eq_canonicalPairing (f : ClassFunctions k C) :
    classFuncChar k C hcomm (unitConjClassIndex k C) f = canonicalPairing k C f 1 := by
  let j₀ := unitConjClassIndex k C
  let e₀ := SimpleClasses.classOfReprIso (𝟙_ (Center C))
  let η₁ : 𝟙_ (Center C) ⟶ adjointCenterObj k C :=
    (Center.forgetInductionAdj k C).unit.app (𝟙_ (Center C))
  let u : j₀.1.repr ⟶ adjointCenterObj k C := e₀.hom ≫ η₁
  have hu := comp_classFunctionsAlgEquivEnd_asHom k C hcomm f j₀ u
  have hcancel : η₁ ≫ (classFunctionsAlgEquivEnd k C f).asHom =
      classFuncChar k C hcomm j₀ f • η₁ := by
    have hc := congrArg (e₀.inv ≫ ·) hu
    calc η₁ ≫ (classFunctionsAlgEquivEnd k C f).asHom
        = e₀.inv ≫ e₀.hom ≫ η₁ ≫ (classFunctionsAlgEquivEnd k C f).asHom :=
          (Iso.inv_hom_id_assoc e₀ _).symm
      _ = e₀.inv ≫ (e₀.hom ≫ η₁) ≫ (classFunctionsAlgEquivEnd k C f).asHom :=
          congrArg (e₀.inv ≫ ·) (Category.assoc e₀.hom η₁ _).symm
      _ = e₀.inv ≫ (classFuncChar k C hcomm j₀ f • (e₀.hom ≫ η₁)) := hc
      _ = classFuncChar k C hcomm j₀ f • (e₀.inv ≫ e₀.hom ≫ η₁) := by
          simp only [Linear.comp_smul]
      _ = classFuncChar k C hcomm j₀ f • η₁ :=
          congrArg (classFuncChar k C hcomm j₀ f • ·) (Iso.inv_hom_id_assoc e₀ _)
  have hcomp := congrArg (fun m : 𝟙_ (Center C) ⟶ adjointCenterObj k C ↦
    m.f ≫ Center.inductionCounitApp (𝟙_ C)) hcancel
  have hfun : ((classFunctionsAlgEquivEnd k C f).asHom).f ≫ Center.inductionCounitApp (𝟙_ C) =
      f.hom := by
    have h1 : (classFunctionsAlgEquivEnd k C f) = (classFunctionsLinearEquivEnd k C f) :=
      DFunLike.congr_fun (classFunctionsAlgEquivEnd_toLinearEquiv k C) f
    rw [h1, ← classFunctionsLinearEquivEnd_symm_hom k C (classFunctionsLinearEquivEnd k C f),
      (classFunctionsLinearEquivEnd k C).symm_apply_apply]
  have htri : η₁.f ≫ Center.inductionCounitApp (𝟙_ C) = 𝟙 (𝟙_ C) :=
    (congrArg (η₁.f ≫ ·) (Center.forgetInductionAdj_counit_app k (𝟙_ C))).symm.trans
      ((Center.forgetInductionAdj k C).left_triangle_components (𝟙_ (Center C)))
  have hlhs : (η₁ ≫ (classFunctionsAlgEquivEnd k C f).asHom).f ≫
      Center.inductionCounitApp (𝟙_ C) = η₁.f ≫ f.hom :=
    (congrArg (· ≫ Center.inductionCounitApp (𝟙_ C)) (Center.comp_f _ _)).trans
      ((Category.assoc η₁.f _ _).trans (congrArg (η₁.f ≫ ·) hfun))
  have hrhs : (classFuncChar k C hcomm j₀ f • η₁).f ≫ Center.inductionCounitApp (𝟙_ C) =
      classFuncChar k C hcomm j₀ f • 𝟙 (𝟙_ C) :=
    (congrArg (· ≫ Center.inductionCounitApp (𝟙_ C)) (Center.smul_f _ _)).trans
      ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ htri))
  have hcomp' : η₁.f ≫ f.hom = classFuncChar k C hcomm j₀ f • 𝟙 (𝟙_ C) :=
    hlhs.symm.trans (hcomp.trans hrhs)
  have h1hom : (1 : CentralElements k C).hom = η₁.f := by
    rw [CentralElements.one_hom, Center.forgetInductionAdj_unit_app_f]
  rw [canonicalPairing_apply]
  exact ((endAlgEquivOfSimple_apply_eq_iff (End.of ((1 : CentralElements k C).hom ≫ f.hom))
    (classFuncChar k C hcomm j₀ f)).2 ((congrArg (· ≫ f.hom) h1hom).trans hcomp')).symm

/-- Value of `classFuncChar` at the unit conjugacy class on an irreducible character:
`classFuncChar k C hcomm (unitConjClassIndex k C) (irredChar k S) = rightDimScalar k S.repr`. -/
theorem classFuncChar_unitConjClassIndex_irredChar (S : SimpleClasses C) :
    classFuncChar k C hcomm (unitConjClassIndex k C) (irredChar k S) = rightDimScalar k S.repr := by
  classical
  rw [classFuncChar_unitConjClassIndex_eq_canonicalPairing, ← sum_centralIdempotent k, map_sum,
    Finset.sum_eq_single S]
  · rw [canonicalPairing_irredChar_centralIdempotent, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro T _ hTS
    rw [canonicalPairing_irredChar_centralIdempotent,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hTS)]
  · simp

/-- In a spherical category, `classFuncChar` at the unit conjugacy class evaluates `irredChar k S`
to `leftDimScalar k S.repr`. -/
theorem classFuncChar_unitConjClassIndex_irredChar_of_spherical [SphericalCategory C]
    (S : SimpleClasses C) :
    classFuncChar k C hcomm (unitConjClassIndex k C) (irredChar k S) = leftDimScalar k S.repr := by
  rw [classFuncChar_unitConjClassIndex_irredChar, leftDimScalar_eq_rightDimScalar]

end ConjClassIdempotents

section ConjClassDualComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
  [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]

/-- Over `ℂ`, `classFuncChar` conjugates dual irreducible characters:
`μ_j(χ_{S*}) = conj (μ_j(χ_S))`. -/
theorem classFuncChar_dual_irredChar (j : ConjClassIndex ℂ C) (S : SimpleClasses C) :
    classFuncChar ℂ C hcomm j (irredChar ℂ S.dual) =
      conj (classFuncChar ℂ C hcomm j (irredChar ℂ S)) := by
  let eK0 := splitK0ScalarAlgEquiv ℂ C
  let ψ : SplitK0.{w'} C →+* ℂ :=
    { toFun := fun x ↦ classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] x))
      map_one' := by rw [← Algebra.TensorProduct.one_def, map_one, map_one]
      map_mul' := fun x y ↦ by
        conv_lhs => rw [← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul]
        rw [map_mul, map_mul]
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero, map_zero]
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add, map_add] }
  have hS : ψ (SplitK0.simpleBasis C S) = classFuncChar ℂ C hcomm j (irredChar ℂ S) := by
    change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] SplitK0.simpleBasis C S)) = _
    rw [SplitK0.simpleBasis_apply, splitK0ScalarAlgEquiv_tmul_of_repr]
  have hSd : ψ (SplitK0.simpleBasis C S.dual) =
      classFuncChar ℂ C hcomm j (irredChar ℂ S.dual) := by
    change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] SplitK0.simpleBasis C S.dual)) = _
    rw [SplitK0.simpleBasis_apply, splitK0ScalarAlgEquiv_tmul_of_repr]
  rw [← hS, ← hSd]
  exact SplitK0.ringHom_apply_simpleBasis_dual ℂ ψ S

end ConjClassDualComplex

/-! ### 2. Trace Pairing, Conjugacy Class Sums, and Shimizu Second Orthogonality -/

section TracePairing

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]

private def tau : ClassFunctions k C →ₗ[k] k :=
  (LinearMap.proj (R := k) (SimpleClasses.classOf (𝟙_ C))).comp
    (irredCharBasis k C).equivFun.toLinearMap

private theorem tau_irredChar [DecidableEq (SimpleClasses C)] (S : SimpleClasses C) :
    tau k C (irredChar k S) = if S = SimpleClasses.classOf (𝟙_ C) then 1 else 0 := by
  simp only [tau, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
    ← irredCharBasis_apply k S, Module.Basis.equivFun_self]

private theorem canonicalPairing_shimizuFourier_symm (hdim : TauCeti.globalDim C ≠ 0)
    (f g : ClassFunctions k C) :
    canonicalPairing k C f ((shimizuFourier k C hdim).symm g) =
      Center.globalDimScalar k C * tau k C (f * g) := by
  classical
  let L : ClassFunctions k C →ₗ[k] ClassFunctions k C →ₗ[k] k :=
    LinearMap.mk₂ k
      (fun a b ↦ canonicalPairing k C a ((shimizuFourier k C hdim).symm b))
      (fun a₁ a₂ b ↦ by simp only [map_add, LinearMap.add_apply])
      (fun r a b ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun a b₁ b₂ ↦ by simp only [map_add])
      (fun r a b ↦ by simp only [map_smul, smul_eq_mul])
  let R : ClassFunctions k C →ₗ[k] ClassFunctions k C →ₗ[k] k :=
    LinearMap.mk₂ k (fun a b ↦ Center.globalDimScalar k C * tau k C (a * b))
      (fun a₁ a₂ b ↦ by simp only [add_mul, map_add, mul_add])
      (fun r a b ↦ by simp only [smul_mul_assoc, map_smul, smul_eq_mul]; ring)
      (fun a b₁ b₂ ↦ by simp only [mul_add, map_add])
      (fun r a b ↦ by simp only [mul_smul_comm, map_smul, smul_eq_mul]; ring)
  suffices h : L = R from LinearMap.congr_fun (LinearMap.congr_fun h f) g
  refine (irredCharBasis k C).ext fun S ↦ (irredCharBasis k C).ext fun T ↦ ?_
  simp only [L, R, LinearMap.mk₂_apply, irredCharBasis_apply]
  rw [shimizuFourier_symm_irredChar, map_smul, canonicalPairing_irredChar_centralIdempotent,
    irredChar_mul, map_sum]
  simp only [map_smul, tau_irredChar, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, TauCeti.fusionCoeff_classOf_unit,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  by_cases hST : S = T.dual
  · subst hST
    simp only [↓reduceIte, rightDimScalar_dual_repr,
      div_mul_cancel₀ _ (leftDimScalar_ne_zero_of_simple k T.repr)]
  · simp [hST]

include k in
omit [IsFiniteSemisimpleCategory C] in
private lemma leftDim_adjointObj_eq_globalDim :
    TauCeti.leftDim (adjointObj C) = TauCeti.globalDim C := by
  have hsc (S : SimpleClasses C) (Y : C) :
      (λ_ Y).inv ≫ TauCeti.leftDim S.repr ▷ Y ≫ (λ_ Y).hom =
        (ρ_ Y).inv ≫ Y ◁ TauCeti.leftDim S.repr ≫ (ρ_ Y).hom := by
    simp only [← leftDimScalar_smul_id k S.repr, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id,
      Linear.comp_smul, Linear.smul_comp, Category.id_comp, (λ_ Y).inv_hom_id, (ρ_ Y).inv_hom_id]
  rw [TauCeti.leftDim_biproduct (X := Center.inductionSummand (𝟙_ C)),
    TauCeti.globalDim_eq_sum_leftDim_comp_rightDim]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  change TauCeti.leftDim (S.repr ⊗ (𝟙_ C ⊗ S.reprᘁ)) = _
  rw [TauCeti.leftDim_tensor_eq_comp S.repr (𝟙_ C ⊗ S.reprᘁ) (hsc S (𝟙_ C ⊗ S.reprᘁ)),
    TauCeti.leftDim_congr (λ_ S.reprᘁ), TauCeti.leftDim_rightDual]

private def irredCharComponentLocal (S : SimpleClasses C) :
    Center.inductionSummand (𝟙_ C) S ⟶ 𝟙_ C :=
  S.repr ◁ (λ_ S.reprᘁ).hom ≫
    @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] in
private lemma irredChar_hom_eq_local (U : SimpleClasses C) :
    (irredChar k U).hom =
      biproduct.π (Center.inductionSummand (𝟙_ C)) U ≫ irredCharComponentLocal C U :=
  irredChar_hom k U

include k in
private lemma leftTrace_classFunctionsAlgEquivEnd_irredChar_ne_unit
    {U : SimpleClasses C} (hU : U ≠ SimpleClasses.classOf (𝟙_ C)) :
    TauCeti.leftTrace (classFunctionsAlgEquivEnd k C (irredChar k U)).asHom.f = 0 := by
  classical
  let S₁ := Center.inductionSummand (𝟙_ C)
  let A := adjointObj C
  have htr : TauCeti.leftTrace (classFunctionsAlgEquivEnd k C (irredChar k U)).asHom.f =
      ∑ T : SimpleClasses C, TauCeti.leftTrace (biproduct.ι S₁ T ≫
        ((classFunctionsAlgEquivEnd k C (irredChar k U)).asHom.f : adjointObj C ⟶ adjointObj C) ≫
        biproduct.π S₁ T) :=
    TauCeti.leftTrace_biproduct (X := S₁) _
  rw [htr]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  have hf : ((classFunctionsAlgEquivEnd k C (irredChar k U)).asHom).f =
      Center.inductionUnitHom (adjointCenterObj k C) ≫
        Center.inductionMap (irredChar k U).hom := by
    have h1 : classFunctionsAlgEquivEnd k C (irredChar k U) =
        classFunctionsLinearEquivEnd k C (irredChar k U) :=
      DFunLike.congr_fun (classFunctionsAlgEquivEnd_toLinearEquiv k C) _
    rw [h1]
    exact (congrArg Center.Hom.f
        (classFunctionsLinearEquivEnd_apply_asHom k C (irredChar k U))).trans
      ((Center.comp_f _ _).trans (congrArg₂ (· ≫ ·)
        (Center.inductionUnitApp_f k (adjointCenterObj k C))
        (Center.induction_map_f k (adjointObj C) (irredChar k U).hom)))
  have hmap : Center.inductionMap (irredChar k U).hom ≫ biproduct.π S₁ T =
      biproduct.π (Center.inductionSummand A) T ≫
        T.repr ◁ (irredChar k U).hom ▷ T.reprᘁ :=
    biproduct.map_π _ T
  have hβ : ((adjointCenterObj k C).2.β T.repr).hom = Center.inductionβHom k (𝟙_ C) T.repr :=
    Center.inductionHalfBraiding_β_hom k (𝟙_ C) T.repr
  have hunit : Center.inductionUnitHom (adjointCenterObj k C) ≫
        biproduct.π (Center.inductionSummand A) T =
      (ρ_ A).inv ≫ A ◁ η_ T.repr T.reprᘁ ≫ (α_ A T.repr T.reprᘁ).inv ≫
        Center.inductionβHom k (𝟙_ C) T.repr ▷ T.reprᘁ ≫
        (α_ T.repr A T.reprᘁ).hom := by
    refine (Center.inductionUnitHom_comp_π (adjointCenterObj k C) T).trans ?_
    refine (Center.inductionUnitComponent_def (adjointCenterObj k C) T).trans ?_
    exact congrArg (fun φ : A ⊗ T.repr ⟶ T.repr ⊗ A ↦
      (ρ_ A).inv ≫ A ◁ η_ T.repr T.reprᘁ ≫ (α_ A T.repr T.reprᘁ).inv ≫
        φ ▷ T.reprᘁ ≫ (α_ T.repr A T.reprᘁ).hom) hβ
  have hpinch : biproduct.ι S₁ T ≫ (Center.inductionUnitHom (adjointCenterObj k C) ≫
        Center.inductionMap (irredChar k U).hom) ≫ biproduct.π S₁ T =
      (ρ_ (S₁ T)).inv ≫ S₁ T ◁ η_ T.repr T.reprᘁ ≫ (α_ (S₁ T) T.repr T.reprᘁ).inv ≫
        (biproduct.ι S₁ T ▷ T.repr ≫ Center.inductionβHom k (𝟙_ C) T.repr ≫
          T.repr ◁ biproduct.π S₁ U) ▷ T.reprᘁ ≫
        (α_ T.repr (S₁ U) T.reprᘁ).hom ≫
        T.repr ◁ irredCharComponentLocal C U ▷ T.reprᘁ := by
    have hstep1 : biproduct.ι S₁ T ≫ (Center.inductionUnitHom (adjointCenterObj k C) ≫
          Center.inductionMap (irredChar k U).hom) ≫ biproduct.π S₁ T =
        biproduct.ι S₁ T ≫ (Center.inductionUnitHom (adjointCenterObj k C) ≫
          biproduct.π (Center.inductionSummand A) T) ≫
          T.repr ◁ (irredChar k U).hom ▷ T.reprᘁ := by
      refine congrArg (biproduct.ι S₁ T ≫ ·) ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (Center.inductionUnitHom (adjointCenterObj k C) ≫ ·) hmap).trans ?_
      exact (Category.assoc _ _ _).symm
    refine hstep1.trans ?_
    have hstep2 : biproduct.ι S₁ T ≫ (Center.inductionUnitHom (adjointCenterObj k C) ≫
          biproduct.π (Center.inductionSummand A) T) ≫
          T.repr ◁ (irredChar k U).hom ▷ T.reprᘁ =
        biproduct.ι S₁ T ≫ ((ρ_ A).inv ≫ A ◁ η_ T.repr T.reprᘁ ≫
            (α_ A T.repr T.reprᘁ).inv ≫ Center.inductionβHom k (𝟙_ C) T.repr ▷ T.reprᘁ ≫
            (α_ T.repr A T.reprᘁ).hom) ≫
            T.repr ◁ (biproduct.π S₁ U ≫ irredCharComponentLocal C U) ▷ T.reprᘁ := by
      refine congrArg (biproduct.ι S₁ T ≫ ·) ?_
      exact congrArg₂ (· ≫ ·) hunit
        (congrArg (T.repr ◁ · ▷ T.reprᘁ) (irredChar_hom_eq_local k C U))
    refine hstep2.trans ?_
    calc biproduct.ι S₁ T ≫ ((ρ_ A).inv ≫ A ◁ η_ T.repr T.reprᘁ ≫
            (α_ A T.repr T.reprᘁ).inv ≫ Center.inductionβHom k (𝟙_ C) T.repr ▷ T.reprᘁ ≫
            (α_ T.repr A T.reprᘁ).hom) ≫
            T.repr ◁ (biproduct.π S₁ U ≫ irredCharComponentLocal C U) ▷ T.reprᘁ
        = 𝟙 _ ⊗≫ (biproduct.ι S₁ T ▷ 𝟙_ C ≫ A ◁ η_ T.repr T.reprᘁ) ⊗≫
            Center.inductionβHom k (𝟙_ C) T.repr ▷ T.reprᘁ ⊗≫
            T.repr ◁ biproduct.π S₁ U ▷ T.reprᘁ ⊗≫
            T.repr ◁ irredCharComponentLocal C U ▷ T.reprᘁ ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ S₁ T ◁ η_ T.repr T.reprᘁ ⊗≫
            (biproduct.ι S₁ T ▷ T.repr ≫ Center.inductionβHom k (𝟙_ C) T.repr ≫
              T.repr ◁ biproduct.π S₁ U) ▷ T.reprᘁ ⊗≫
            T.repr ◁ irredCharComponentLocal C U ▷ T.reprᘁ ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by monoidal
  have hinner : biproduct.ι S₁ T ≫
        ((classFunctionsAlgEquivEnd k C (irredChar k U)).asHom).f ≫ biproduct.π S₁ T =
      (ρ_ (S₁ T)).inv ≫ S₁ T ◁ η_ T.repr T.reprᘁ ≫ (α_ (S₁ T) T.repr T.reprᘁ).inv ≫
        Center.inductionβComponent k (𝟙_ C) T.repr T U ▷ T.reprᘁ ≫
        (α_ T.repr (S₁ U) T.reprᘁ).hom ≫
        T.repr ◁ irredCharComponentLocal C U ▷ T.reprᘁ := by
    refine (congrArg (fun φ : A ⟶ A ↦ biproduct.ι S₁ T ≫ φ ≫ biproduct.π S₁ T) hf).trans ?_
    refine hpinch.trans ?_
    rw [Center.ι_whiskerRight_inductionβHom_whiskerLeft_π]
  change TauCeti.leftTrace (biproduct.ι S₁ T ≫
    ((classFunctionsAlgEquivEnd k C (irredChar k U)).asHom).f ≫ biproduct.π S₁ T) = 0
  rw [hinner]
  let b := Module.finBasis k (T.repr ⟶ T.repr ⊗ U.repr)
  rw [Center.inductionβComponent_eq k (𝟙_ C) T.repr T U b]
  simp only [sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp,
    TauCeti.leftTrace_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let K : U.repr ⊗ (𝟙_ C ⊗ T.reprᘁ) ⟶ 𝟙_ C ⊗ T.reprᘁ :=
    𝟙 (U.repr ⊗ (𝟙_ C ⊗ T.reprᘁ)) ⊗≫
      (U.repr ⊗ (𝟙_ C ⊗ T.reprᘁ)) ◁ η_ T.repr T.reprᘁ ⊗≫
      (U.repr ◁ 𝟙_ C ◁ (Center.inductionMate k T.repr (b.homDual i))) ▷ T.reprᘁ ⊗≫
      (irredCharComponentLocal C U ▷ T.reprᘁ) ⊗≫ 𝟙 (𝟙_ C ⊗ T.reprᘁ)
  have hterm :
      (ρ_ (S₁ T)).inv ≫ S₁ T ◁ η_ T.repr T.reprᘁ ≫ (α_ (S₁ T) T.repr T.reprᘁ).inv ≫
          Center.inductionTerm k (𝟙_ C) (b.homDual i) (b i) ▷ T.reprᘁ ≫
          (α_ T.repr (S₁ U) T.reprᘁ).hom ≫
          T.repr ◁ irredCharComponentLocal C U ▷ T.reprᘁ =
        (b i ▷ (𝟙_ C ⊗ T.reprᘁ)) ≫ (α_ T.repr U.repr (𝟙_ C ⊗ T.reprᘁ)).hom ≫
          T.repr ◁ K := by
    rw [Center.inductionTerm_apply]
    dsimp only [S₁, K]
    calc _ = 𝟙 _ ⊗≫ (b i ▷ (𝟙_ C ⊗ T.reprᘁ) ▷ 𝟙_ C ≫
              ((T.repr ⊗ U.repr) ⊗ 𝟙_ C ⊗ T.reprᘁ) ◁ η_ T.repr T.reprᘁ) ⊗≫
            T.repr ◁ U.repr ◁ 𝟙_ C ◁
              Center.inductionMate k T.repr (b.homDual i) ▷ T.reprᘁ ⊗≫
            T.repr ◁ irredCharComponentLocal C U ▷ T.reprᘁ ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange (b i ▷ (𝟙_ C ⊗ T.reprᘁ)) (η_ T.repr T.reprᘁ)]
          monoidal
      _ = _ := by monoidal
  rw [hterm, TauCeti.leftTrace_tensorObj (X := T.repr) (Y := 𝟙_ C ⊗ T.reprᘁ)]
  let φ : 𝟙_ C ⟶ U.repr :=
    @ExactPairing.coevaluation C _ _ T.reprᘁ T.repr (pivotalExactPairing T.repr) ≫
      T.reprᘁ ◁ b i ≫ (α_ T.reprᘁ T.repr U.repr).inv ≫
      ε_ T.repr T.reprᘁ ▷ U.repr ≫ (λ_ U.repr).hom
  have hφ0 : φ = 0 := by
    let e1 := SimpleClasses.classOfReprIso (𝟙_ C)
    have horth := SimpleClasses.homOrthogonal_repr hU.symm
    have h0 := congrArg (e1.inv ≫ ·) (@Subsingleton.elim _ horth (e1.hom ≫ φ) 0)
    rwa [← Category.assoc, e1.inv_hom_id, Category.id_comp, comp_zero] at h0
  have hcomp :
      (λ_ (𝟙_ C ⊗ T.reprᘁ)).inv ≫
          @ExactPairing.coevaluation C _ _ T.reprᘁ T.repr (pivotalExactPairing T.repr) ▷
            (𝟙_ C ⊗ T.reprᘁ) ≫
          (α_ T.reprᘁ T.repr (𝟙_ C ⊗ T.reprᘁ)).hom ≫
          T.reprᘁ ◁ ((b i ▷ (𝟙_ C ⊗ T.reprᘁ)) ≫
            (α_ T.repr U.repr (𝟙_ C ⊗ T.reprᘁ)).hom ≫ T.repr ◁ K) ≫
          (α_ T.reprᘁ T.repr (𝟙_ C ⊗ T.reprᘁ)).inv ≫
          ε_ T.repr T.reprᘁ ▷ (𝟙_ C ⊗ T.reprᘁ) ≫ (λ_ (𝟙_ C ⊗ T.reprᘁ)).hom =
        (λ_ (𝟙_ C ⊗ T.reprᘁ)).inv ≫ φ ▷ (𝟙_ C ⊗ T.reprᘁ) ≫ K := by
    let Y := 𝟙_ C ⊗ T.reprᘁ
    let W := U.repr ⊗ Y
    have hex : (T.reprᘁ ⊗ T.repr) ◁ K ≫ ε_ T.repr T.reprᘁ ▷ Y =
        ε_ T.repr T.reprᘁ ▷ W ≫ 𝟙_ C ◁ K :=
      whisker_exchange (ε_ T.repr T.reprᘁ) K
    have hnat : 𝟙_ C ◁ K ≫ (λ_ Y).hom = (λ_ W).hom ≫ K :=
      leftUnitor_naturality K
    calc _ = 𝟙 Y ⊗≫
              @ExactPairing.coevaluation C _ _ T.reprᘁ T.repr (pivotalExactPairing T.repr) ▷ Y ⊗≫
              (T.reprᘁ ◁ b i) ▷ Y ⊗≫
              ((T.reprᘁ ⊗ T.repr) ◁ K ≫ ε_ T.repr T.reprᘁ ▷ Y) ⊗≫ 𝟙 Y := by monoidal
      _ = 𝟙 Y ⊗≫
              @ExactPairing.coevaluation C _ _ T.reprᘁ T.repr (pivotalExactPairing T.repr) ▷ Y ⊗≫
              (T.reprᘁ ◁ b i) ▷ Y ⊗≫
              (ε_ T.repr T.reprᘁ ▷ W ≫ 𝟙_ C ◁ K) ⊗≫ 𝟙 Y := by rw [hex]
      _ = 𝟙 Y ⊗≫
              @ExactPairing.coevaluation C _ _ T.reprᘁ T.repr (pivotalExactPairing T.repr) ▷ Y ⊗≫
              (T.reprᘁ ◁ b i) ▷ Y ⊗≫
              ε_ T.repr T.reprᘁ ▷ W ⊗≫ (𝟙_ C ◁ K ≫ (λ_ Y).hom) := by monoidal
      _ = 𝟙 Y ⊗≫
              @ExactPairing.coevaluation C _ _ T.reprᘁ T.repr (pivotalExactPairing T.repr) ▷ Y ⊗≫
              (T.reprᘁ ◁ b i) ▷ Y ⊗≫
              ε_ T.repr T.reprᘁ ▷ W ⊗≫ ((λ_ W).hom ≫ K) := by rw [hnat]
      _ = _ := by dsimp only [φ, Y, W]; monoidal
  rw [hcomp, hφ0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero,
    TauCeti.leftTrace_zero]

private theorem endAlgEquivOfSimple_leftTrace_classFunctionsAlgEquivEnd
    (f : ClassFunctions k C) :
    endAlgEquivOfSimple k (𝟙_ C)
        (End.of (TauCeti.leftTrace (classFunctionsAlgEquivEnd k C f).asHom.f)) =
      Center.globalDimScalar k C * tau k C f := by
  classical
  let L : ClassFunctions k C →ₗ[k] k :=
    { toFun := fun g ↦ endAlgEquivOfSimple k (𝟙_ C)
        (End.of (TauCeti.leftTrace (classFunctionsAlgEquivEnd k C g).asHom.f))
      map_add' := fun a b ↦ by
        simp only [map_add, End.add_asHom, Center.add_f, TauCeti.leftTrace_add]
        exact map_add (endAlgEquivOfSimple k (𝟙_ C)) _ _
      map_smul' := fun r a ↦ by
        simp only [map_smul, End.smul_asHom, Center.smul_f, TauCeti.leftTrace_smul,
          RingHom.id_apply]
        exact map_smul (endAlgEquivOfSimple k (𝟙_ C)) r _ }
  let R : ClassFunctions k C →ₗ[k] k := (Center.globalDimScalar k C) • tau k C
  suffices h : L = R from LinearMap.congr_fun h f
  refine (irredCharBasis k C).ext fun U ↦ ?_
  simp only [L, R, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
    irredCharBasis_apply, tau_irredChar]
  by_cases hU : U = SimpleClasses.classOf (𝟙_ C)
  · subst hU
    simp only [↓reduceIte, mul_one, irredChar_unit, map_one, End.one_asHom, Center.id_f,
      TauCeti.leftTrace_id, adjointCenterObj_fst, leftDim_adjointObj_eq_globalDim k C,
      Center.globalDimScalar_def]
  · simp only [hU, ↓reduceIte, mul_zero,
      leftTrace_classFunctionsAlgEquivEnd_irredChar_ne_unit k C hU]
    change (endAlgEquivOfSimple k (𝟙_ C)) 0 = 0
    exact map_zero _

end TracePairing

/-! ### 3. Conjugacy Class Sums and Shimizu Second Orthogonality -/

section ConjClassSums

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w'} C] [IsFiniteSemisimpleCategory (Center C)]
  [Finite (SimpleClasses (Center C))] (hdim : TauCeti.globalDim C ≠ 0)
  (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)

/-- The **categorical conjugacy class sum** `C_j := F_λ⁻¹(F_j) ∈ CentralElements k C`
corresponding to a conjugacy class index `j : ConjClassIndex k C`. -/
def conjClassSum (j : ConjClassIndex k C) : CentralElements k C :=
  (shimizuFourier k C hdim).symm (primClassIdem k C hcomm j)

/-- The conjugacy class sums `{C_j}` form a `k`-basis of `CentralElements k C`. -/
def conjClassSumBasis : Module.Basis (ConjClassIndex k C) k (CentralElements k C) :=
  (primClassIdemBasis k C hcomm).map (shimizuFourier k C hdim).symm

@[simp] theorem conjClassSumBasis_apply (j : ConjClassIndex k C) :
    conjClassSumBasis k C hdim hcomm j = conjClassSum k C hdim hcomm j := by
  simp [conjClassSumBasis, conjClassSum]

/-- The scaled integral decomposes as the sum of all conjugacy class sums:
`scaledIntegral k C = ∑ j, conjClassSum j`. -/
theorem scaledIntegral_eq_sum_conjClassSum :
    scaledIntegral k C = ∑ j : ConjClassIndex k C, conjClassSum k C hdim hcomm j := by
  apply (shimizuFourier k C hdim).injective
  rw [shimizuFourier_scaledIntegral, map_sum]
  simp only [conjClassSum, (shimizuFourier k C hdim).apply_symm_apply,
    sum_primClassIdem_eq_one]

/-- Dual-basis relation between `primClassIdem` and `conjClassSum`:
`⟨F_i, C_j⟩ = δ_{i, j} dim_L(C^i)`. -/
theorem canonicalPairing_primClassIdem_conjClassSum [DecidableEq (ConjClassIndex k C)]
    (i j : ConjClassIndex k C) :
    canonicalPairing k C (primClassIdem k C hcomm i) (conjClassSum k C hdim hcomm j) =
      if i = j then leftDimScalar k i.1.repr.1 else 0 := by
  rw [conjClassSum, canonicalPairing_shimizuFourier_symm,
    ← endAlgEquivOfSimple_leftTrace_classFunctionsAlgEquivEnd, primClassIdem_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, leftTrace_classFunctionsAlgEquivEnd_primClassIdem, leftDimScalar_def]
  · simp only [hij, ↓reduceIte, map_zero, End.zero_asHom, Center.zero_f, TauCeti.leftTrace_zero]
    change (endAlgEquivOfSimple k (𝟙_ C)) 0 = 0
    exact map_zero _

omit [EssentiallySmall.{w', v, u} C] [Finite (SimpleClasses (Center C))] in
/-- The left pivotal dimension scalar `leftDimScalar k j.1.repr.1` of every conjugacy class
object is nonzero when `globalDim C ≠ 0`. -/
theorem leftDimScalar_conjClass_ne_zero (j : ConjClassIndex k C) :
    leftDimScalar k j.1.repr.1 ≠ 0 := by
  intro h0
  have h1 : TauCeti.leftDim j.1.repr.1 = 0 := by
    rw [← leftDimScalar_smul_id k j.1.repr.1, h0, zero_smul]
  have h2 : TauCeti.leftDim j.1.repr = 0 := by
    apply Center.ext
    rw [Center.leftDim_f, h1, Center.zero_f]
    rfl
  exact TauCeti.leftDim_ne_zero_of_simple (k := k) j.1.repr h2

/-- Expressing the central character `classFuncChar j` via the canonical pairing with
`conjClassSum j`: `μ_j(f) = ⟨f, dim_L(C^j)⁻¹ • C_j⟩`. -/
theorem classFuncChar_eq_canonicalPairing (j : ConjClassIndex k C) (f : ClassFunctions k C) :
    classFuncChar k C hcomm j f =
      canonicalPairing k C f
        ((leftDimScalar k j.1.repr.1)⁻¹ • conjClassSum k C hdim hcomm j) := by
  classical
  have hpair : canonicalPairing k C f (conjClassSum k C hdim hcomm j) =
      classFuncChar k C hcomm j f * leftDimScalar k j.1.repr.1 := by
    conv_lhs => rw [eq_sum_classFuncChar_smul_primClassIdem k C hcomm f]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply,
      smul_eq_mul, canonicalPairing_primClassIdem_conjClassSum, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [map_smul, smul_eq_mul, hpair, mul_left_comm,
    inv_mul_cancel₀ (leftDimScalar_conjClass_ne_zero k C j), mul_one]

/-- Value of the central character `centralElementChar k S` on `conjClassSum j`:
`ω_S(C_j) = (leftDimScalar k j.1.repr.1 / rightDimScalar k S.repr) * μ_j(χ_S)`. -/
theorem centralElementChar_conjClassSum (S : SimpleClasses C) (j : ConjClassIndex k C) :
    centralElementChar k S (conjClassSum k C hdim hcomm j) =
      (leftDimScalar k j.1.repr.1 / rightDimScalar k S.repr) *
        classFuncChar k C hcomm j (irredChar k S) := by
  classical
  have hL : canonicalPairing k C (irredChar k S) (conjClassSum k C hdim hcomm j) =
      centralElementChar k S (conjClassSum k C hdim hcomm j) * rightDimScalar k S.repr := by
    conv_lhs => rw [eq_sum_centralElementChar_smul k (conjClassSum k C hdim hcomm j)]
    rw [map_sum, Finset.sum_eq_single S]
    · simp only [map_smul, smul_eq_mul, canonicalPairing_irredChar_centralIdempotent,
        ↓reduceIte]
    · intro T _ hTS
      simp only [map_smul, smul_eq_mul, canonicalPairing_irredChar_centralIdempotent,
        ite_eq_right_iff.mpr fun h ↦ absurd h hTS.symm, mul_zero]
    · simp
  have hR : canonicalPairing k C (irredChar k S) (conjClassSum k C hdim hcomm j) =
      leftDimScalar k j.1.repr.1 * classFuncChar k C hcomm j (irredChar k S) := by
    have h1 := congrArg (leftDimScalar k j.1.repr.1 * ·)
      (classFuncChar_eq_canonicalPairing k C hdim hcomm j (irredChar k S))
    rw [map_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (leftDimScalar_conjClass_ne_zero k C j), one_mul] at h1
    exact h1.symm
  have hrd := rightDimScalar_ne_zero_of_simple k S.repr
  exact mul_right_cancel₀ hrd (by rw [← hL, hR]; field_simp [hrd])

/-- The unit conjugacy class sum `conjClassSum ... (unitConjClassIndex k C)` is `1` in
`CentralElements k C`. -/
@[simp] theorem conjClassSum_unitConjClassIndex :
    conjClassSum k C hdim hcomm (unitConjClassIndex k C) = 1 := by
  rw [eq_sum_centralElementChar_smul k (conjClassSum k C hdim hcomm (unitConjClassIndex k C)),
    eq_sum_centralElementChar_smul k (1 : CentralElements k C)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  rw [map_one, centralElementChar_conjClassSum, classFuncChar_unitConjClassIndex_irredChar]
  have hdim1 : leftDimScalar k (unitConjClassIndex k C).1.repr.1 = 1 := by
    have e1 : (unitConjClassIndex k C).1.repr.1 ≅ 𝟙_ C :=
      (Center.forget C).mapIso (SimpleClasses.classOfReprIso (𝟙_ (Center C)))
    exact (leftDimScalar_congr k e1).trans (leftDimScalar_unit k)
  rw [hdim1, one_div_mul_cancel (rightDimScalar_ne_zero_of_simple k S.repr)]

include hdim in
/-- Expansion of `primClassIdem k C hcomm j` in the irreducible character basis `irredChar k S`. -/
theorem primClassIdem_eq_sum_irredChar (j : ConjClassIndex k C) :
    primClassIdem k C hcomm j =
      ∑ S : SimpleClasses C,
        (leftDimScalar k j.1.repr.1 *
          classFuncChar k C hcomm j (irredChar k S.dual) / Center.globalDimScalar k C) •
            irredChar k S := by
  have hconj : conjClassSum k C hdim hcomm j =
      ∑ S : SimpleClasses C,
        ((leftDimScalar k j.1.repr.1 / rightDimScalar k S.repr) *
          classFuncChar k C hcomm j (irredChar k S)) • centralIdempotent k S := by
    conv_lhs => rw [eq_sum_centralElementChar_smul k (conjClassSum k C hdim hcomm j)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [centralElementChar_conjClassSum k C hdim hcomm]
  have hfourier := congrArg (shimizuFourier k C hdim) hconj
  rw [conjClassSum, (shimizuFourier k C hdim).apply_symm_apply, map_sum] at hfourier
  refine hfourier.trans ?_
  let dualEquiv : SimpleClasses C ≃ SimpleClasses C :=
    ⟨SimpleClasses.dual, SimpleClasses.dual, SimpleClasses.dual_dual, SimpleClasses.dual_dual⟩
  have h1 :
      ∑ S : SimpleClasses C,
        (shimizuFourier k C hdim)
          ((leftDimScalar k j.1.repr.1 / rightDimScalar k S.repr *
            classFuncChar k C hcomm j (irredChar k S)) • centralIdempotent k S) =
      ∑ S : SimpleClasses C,
        (leftDimScalar k j.1.repr.1 * classFuncChar k C hcomm j (irredChar k S.dual.dual) /
          Center.globalDimScalar k C) • irredChar k S.dual := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, shimizuFourier_apply, shimizuFourierMap_centralIdempotent, smul_smul,
      SimpleClasses.dual_dual]
    congr 1
    have hrd := rightDimScalar_ne_zero_of_simple k S.repr
    field_simp [hrd]
  refine h1.trans ?_
  exact Equiv.sum_comp dualEquiv fun S : SimpleClasses C ↦
    (leftDimScalar k j.1.repr.1 * classFuncChar k C hcomm j (irredChar k S.dual) /
      Center.globalDimScalar k C) • irredChar k S

include hdim in
/-- **Shimizu second orthogonality relation**:
`dim_L(C^j) * ∑ S, μ_i(χ_S) μ_j(χ_{S*}) = δ_{i, j} globalDim C`. -/
theorem shimizu_second_orthogonality [DecidableEq (ConjClassIndex k C)]
    (i j : ConjClassIndex k C) :
    leftDimScalar k j.1.repr.1 *
        ∑ S : SimpleClasses C,
          classFuncChar k C hcomm i (irredChar k S) *
            classFuncChar k C hcomm j (irredChar k S.dual) =
      if i = j then Center.globalDimScalar k C else 0 := by
  have hval := congrArg (classFuncChar k C hcomm i)
    (primClassIdem_eq_sum_irredChar k C hdim hcomm j)
  rw [classFuncChar_primClassIdem, map_sum] at hval
  have hsum_eq :
      ∑ S : SimpleClasses C,
        classFuncChar k C hcomm i
          ((leftDimScalar k j.1.repr.1 * classFuncChar k C hcomm j (irredChar k S.dual) /
              Center.globalDimScalar k C) • irredChar k S) =
      (leftDimScalar k j.1.repr.1 *
        ∑ S : SimpleClasses C,
          classFuncChar k C hcomm i (irredChar k S) *
            classFuncChar k C hcomm j (irredChar k S.dual)) /
        Center.globalDimScalar k C := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  have hval' := hval.trans hsum_eq
  have hgd : Center.globalDimScalar k C ≠ 0 := (Center.globalDimScalar_ne_zero_iff k C).2 hdim
  have hmul := congrArg (· * Center.globalDimScalar k C) hval'
  rw [div_mul_cancel₀ _ hgd] at hmul
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul] at hmul
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact hmul.symm
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, zero_mul] at hmul
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact hmul.symm

end ConjClassSums

/-! ### 4. Second Orthogonality Over `ℂ` and ENO Class-Dimension Divisibility -/

section ComplexClassDims

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

/-- In a weakly integral complex fusion category, every conjugacy class object `j.1.repr.1` lies
in `adjointSubcatProp C` and has a positive integer Frobenius–Perron dimension. -/
theorem exists_pos_nat_eq_frobeniusPerronDim_conjClass
    (hWI : IsWeaklyIntegral.{w'} ℂ C) (j : ConjClassIndex ℂ C) :
    ∃ n : ℕ, 0 < n ∧ TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 = (n : ℝ) := by
  classical
  have hnontriv : Nontrivial (j.1.repr ⟶ adjointCenterObj ℂ C) :=
    not_subsingleton_iff_nontrivial.mp j.2
  obtain ⟨u, hu⟩ := exists_ne (0 : j.1.repr ⟶ adjointCenterObj ℂ C)
  have hmono : Mono u := (Preadditive.mono_iff_cancel_zero u).2 fun {Z} g hg ↦ by
    by_contra hg0
    have hne : kernel.ι u ≠ 0 := fun hk ↦ hg0 (by
      rw [← kernel.lift_ι u g hg, hk, comp_zero])
    have _ : IsIso (kernel.ι u) := (Simple.mono_isIso_iff_nonzero (kernel.ι u)).2 hne
    exact hu (by
      rw [← Category.id_comp u, ← IsIso.inv_hom_id (kernel.ι u), Category.assoc,
        kernel.condition, comp_zero])
  have huf_ne : u.f ≠ 0 := fun h0 ↦ hu (Center.ext (f := u) (g := 0) h0)
  have _ : Mono u.f := (Center.forget C).map_mono u
  have hadjA : adjointSubcatProp C (adjointObj C) := by
    refine (adjointSubcatProp C).prop_of_iso
      (biproduct.isoProduct (Center.inductionSummand (𝟙_ C))).symm
      ((adjointSubcatProp C).prop_product fun S ↦ ?_)
    let eS : S.repr ⊗ (𝟙_ C ⊗ S.reprᘁ) ≅ S.repr ⊗ S.reprᘁ :=
      tensorIso (Iso.refl _) (λ_ S.reprᘁ)
    refine (adjointSubcatProp C).prop_of_iso eS.symm ?_
    rw [adjointSubcatProp_def, simpleSetObjProp_iff]
    intro T hT
    rw [← SimpleClasses.classOf_repr T, simpleMultiplicities_apply_classOf_ne_zero_iff] at hT
    obtain ⟨f, hf⟩ := hT
    exact SimpleClasses.IsAdjoint.of_tensor_rightDual S T f hf
  have hadjZ : adjointSubcatProp C j.1.repr.1 :=
    (adjointSubcatProp C).prop_of_mono u.f hadjA
  have hintAdj := isIntegral_adjointSubcat_of_isWeaklyIntegral (k := ℂ) hWI
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
  have hsum : ∀ X : C, adjointSubcatProp C X →
      ∃ m : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ X = (m : ℝ) := fun X hX ↦ by
    let Xsub : (adjointSubcatProp C).FullSubcategory := ⟨X, hX⟩
    rw [← frobeniusPerronDim_fullSubcategory_eq (adjointSubcatProp C) ℂ Xsub,
      TauCeti.frobeniusPerronDim_eq_sum]
    choose c hc using hintAdj
    refine ⟨∑ S : SimpleClasses (adjointSubcatProp C).FullSubcategory,
      TauCeti.simpleMultiplicities Xsub S * c S, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun S _ ↦ by rw [hc S]
  obtain ⟨n, hn⟩ := hsum j.1.repr.1 hadjZ
  have hpos : (0 : ℝ) < TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 :=
    (TauCeti.frobeniusPerronDim_pos_iff ℂ j.1.repr.1).2 fun h0 ↦ huf_ne <| by
      rw [← Category.id_comp u.f, (Limits.IsZero.iff_id_eq_zero _).1 h0, zero_comp]
  have hpos' : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := hn ▸ hpos
    exact_mod_cast this
  exact ⟨n, hpos', hn⟩

/-- Under the canonical spherical structure (`∀ X, leftDim X = FPdim X • 𝟙`), Shimizu's second
orthogonality expresses `FPdim(C) / FPdim(F(C^j))` as `∑ S, ‖μ_j(χ_S)‖^2`. -/
theorem frobeniusPerronGlobalDim_div_conjClass_eq_sum_norm_sq
    [PivotalCategory C] (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (j : ConjClassIndex ℂ C) :
    TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C /
        TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 =
      ∑ S : SimpleClasses C, ‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2 := by
  classical
  have _ : TauCeti.IsPseudoUnitary.{w'} C :=
    TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
  have hdim : TauCeti.globalDim C ≠ 0 := Center.globalDim_ne_zero_of_isPseudoUnitary
  have _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hdim
  have h2 := shimizu_second_orthogonality ℂ C hdim hcomm j j
  simp only [↓reduceIte] at h2
  have hgd : Center.globalDimScalar ℂ C = (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) := by
    rw [Center.globalDimScalar_def, TauCeti.IsPseudoUnitary.globalDim_eq.{w'}]
    exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl
  have hlj : leftDimScalar ℂ j.1.repr.1 = (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) := by
    rw [leftDimScalar_def, hpos j.1.repr.1]
    exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl
  rw [hgd, hlj] at h2
  have hsum : ∑ S : SimpleClasses C,
      classFuncChar ℂ C hcomm j (irredChar ℂ S) *
        classFuncChar ℂ C hcomm j (irredChar ℂ S.dual) =
      ((∑ S : SimpleClasses C, ‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [classFuncChar_dual_irredChar, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [hsum] at h2
  have hreal : TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 *
      ∑ S : SimpleClasses C, ‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2 =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h2)
  have hfp_pos : (0 : ℝ) < TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 := by
    rw [← Center.frobeniusPerronDim_center_eq_forget ℂ j.1.repr]
    exact TauCeti.frobeniusPerronDim_pos_of_simple ℂ j.1.repr
  exact (div_eq_iff hfp_pos.ne').mpr (by rw [mul_comm]; exact hreal.symm)

private theorem frobeniusPerronDim_conjClass_dvd_of_pos
    [PivotalCategory C] [IsFiniteSemisimpleCategory (Center C)]
    [Finite (SimpleClasses (Center C))] (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hWI : IsWeaklyIntegral.{w'} ℂ C) (j : ConjClassIndex ℂ C)
    {n : ℕ} (hn : TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 = (n : ℝ)) :
    n ∣ hWI.fpDimNat := by
  classical
  have _ : TauCeti.IsPseudoUnitary.{w'} C :=
    TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
  have hdim : TauCeti.globalDim C ≠ 0 := Center.globalDim_ne_zero_of_isPseudoUnitary
  have _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hdim
  have hdiv := frobeniusPerronGlobalDim_div_conjClass_eq_sum_norm_sq hcomm hpos j
  rw [hWI.fpDimNat_spec, hn] at hdiv
  have hint_char (S : SimpleClasses C) :
      _root_.IsIntegral ℤ (classFuncChar ℂ C hcomm j (irredChar ℂ S)) := by
    let eK0 := splitK0ScalarAlgEquiv ℂ C
    let ψ : SplitK0.{w'} C →+* ℂ :=
      { toFun := fun x ↦ classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] x))
        map_one' := by rw [← Algebra.TensorProduct.one_def, map_one, map_one]
        map_mul' := fun x y ↦ by
          conv_lhs => rw [← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul]
          rw [map_mul, map_mul]
        map_zero' := by rw [TensorProduct.tmul_zero, map_zero, map_zero]
        map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add, map_add] }
    have hS : ψ (SplitK0.simpleBasis C S) = classFuncChar ℂ C hcomm j (irredChar ℂ S) := by
      change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] SplitK0.simpleBasis C S)) = _
      rw [SplitK0.simpleBasis_apply, splitK0ScalarAlgEquiv_tmul_of_repr]
    rw [← hS]
    exact TauCeti.SplitK0.isIntegral_ringHom_apply ψ (SplitK0.simpleBasis C S)
  have hint_sum : _root_.IsIntegral ℤ
      (((∑ S : SimpleClasses C, ‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2 : ℝ) : ℂ)) := by
    have heq : ((∑ S : SimpleClasses C,
          ‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2 : ℝ) : ℂ) =
        ∑ S : SimpleClasses C,
          classFuncChar ℂ C hcomm j (irredChar ℂ S) *
            classFuncChar ℂ C hcomm j (irredChar ℂ S.dual) := by
      push_cast
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [classFuncChar_dual_irredChar, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [heq]
    refine Finset.sum_induction _ (fun x : ℂ ↦ _root_.IsIntegral ℤ x)
      (fun _ _ ha hb ↦ ha.add hb) isIntegral_zero fun S _ ↦ ?_
    exact (hint_char S).mul (hint_char S.dual)
  have hint_q : _root_.IsIntegral ℤ
      (((hWI.fpDimNat : ℚ) / (n : ℚ) : ℚ) : ℂ) := by
    have hqeq : (((hWI.fpDimNat : ℚ) / (n : ℚ) : ℚ) : ℂ) =
        ((∑ S : SimpleClasses C, ‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2 : ℝ) : ℂ) := by
      have hr : (((hWI.fpDimNat : ℚ) / (n : ℚ) : ℚ) : ℝ) = (hWI.fpDimNat : ℝ) / (n : ℝ) := by
        push_cast; rfl
      rw [← Complex.coe_algebraMap, Complex.coe_algebraMap]
      exact Complex.ofReal_inj.mpr (hr.trans hdiv)
    rw [hqeq]
    exact hint_sum
  let _ : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_ratCast_iff (R := ℤ) (K := ℂ)).mp hint_q)
  have hnpos : 0 < n := by
    have hfp_pos : (0 : ℝ) < TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 := by
      rw [← Center.frobeniusPerronDim_center_eq_forget ℂ j.1.repr]
      exact TauCeti.frobeniusPerronDim_pos_of_simple ℂ j.1.repr
    have h1 : (0 : ℝ) < (n : ℝ) := hn ▸ hfp_pos
    exact_mod_cast h1
  have hzq : (z : ℚ) = (hWI.fpDimNat : ℚ) / (n : ℚ) := by simpa using hz
  have hzn : (z : ℤ) * (n : ℤ) = (hWI.fpDimNat : ℤ) := by
    have hq := congrArg (· * (n : ℚ)) hzq
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hnpos.ne')] at hq
    exact_mod_cast hq
  have hz0 : (0 : ℤ) ≤ z := by
    have hq0 : (0 : ℚ) ≤ (z : ℚ) := by rw [hzq]; positivity
    exact_mod_cast hq0
  exact ⟨z.toNat, by
    have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    zify; rw [hz', mul_comm, hzn]⟩

private theorem dvd_of_existsUnique_canonical_pivotal
    (P₀ : PivotalCategory C)
    (hP₀_dim : ∀ X : C,
      @TauCeti.leftDim C _ _ _ P₀ X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hWI : IsWeaklyIntegral.{w'} ℂ C) (j : ConjClassIndex ℂ C)
    {n : ℕ} (hn : TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 = (n : ℝ)) :
    n ∣ hWI.fpDimNat := by
  let _ := P₀
  let _ : TauCeti.IsPseudoUnitary.{w'} C :=
    TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hP₀_dim X
  have hdim₀ : TauCeti.globalDim C ≠ 0 := Center.globalDim_ne_zero_of_isPseudoUnitary
  let _ : TauCeti.IsFiniteSemisimpleCategory (Center C) :=
    Center.isFiniteSemisimpleCategory_of_globalDim_ne_zero ℂ hdim₀
  let _ : Finite (SimpleClasses (Center C)) :=
    Center.finite_simpleClasses_of_globalDim_ne_zero ℂ hdim₀
  exact frobeniusPerronDim_conjClass_dvd_of_pos hcomm hP₀_dim hWI j hn

/-- **ENO conjugacy-class divisibility**: in a weakly integral pseudo-unitary fusion category
over `ℂ` with commutative `SplitK0`, the integer Frobenius–Perron dimension of every conjugacy class
divides `FPdim(C)`. -/
theorem frobeniusPerronDim_conjClass_dvd_frobeniusPerronGlobalDim
    [PivotalCategory C] [IsPseudoUnitary.{w'} C]
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hWI : IsWeaklyIntegral.{w'} ℂ C) (j : ConjClassIndex ℂ C)
    {n : ℕ} (hn : TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 = (n : ℝ)) :
    n ∣ hWI.fpDimNat := by
  obtain ⟨P₀, ⟨hP₀_dim, _⟩, _⟩ :=
    TauCeti.IsPseudoUnitary.existsUnique_pivotalCategory (C := C)
  exact dvd_of_existsUnique_canonical_pivotal P₀ hP₀_dim hcomm hWI j hn

end ComplexClassDims

/-! ### 5. Class Structure Constants -/

section ClassStructConst

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w'} C] [IsFiniteSemisimpleCategory (Center C)]
  [Finite (SimpleClasses (Center C))] (hdim : TauCeti.globalDim C ≠ 0)
  (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)

/-- Structure constants `c^l_{i j}` of `CentralElements k C` in the conjugacy class sum basis:
`C_i * C_j = ∑ l, classStructConst k C hcomm i j l • C_l`. -/
def classStructConst (i j l : ConjClassIndex k C) : k :=
  (conjClassSumBasis k C hdim hcomm).repr
    (conjClassSum k C hdim hcomm i * conjClassSum k C hdim hcomm j) l

/-- Multiplication of two conjugacy class sums expanded via `classStructConst`. -/
theorem conjClassSum_mul (i j : ConjClassIndex k C) :
    conjClassSum k C hdim hcomm i * conjClassSum k C hdim hcomm j =
      ∑ l : ConjClassIndex k C,
        classStructConst k C hdim hcomm i j l • conjClassSum k C hdim hcomm l := by
  conv_lhs =>
    rw [← (conjClassSumBasis k C hdim hcomm).sum_repr
      (conjClassSum k C hdim hcomm i * conjClassSum k C hdim hcomm j)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conjClassSumBasis_apply, classStructConst]

@[simp] theorem classStructConst_unit_left [DecidableEq (ConjClassIndex k C)]
    (j l : ConjClassIndex k C) :
    classStructConst k C hdim hcomm (unitConjClassIndex k C) j l = if j = l then 1 else 0 := by
  simp only [classStructConst, conjClassSum_unitConjClassIndex, one_mul,
    ← conjClassSumBasis_apply k C hdim hcomm j, Module.Basis.repr_self, Finsupp.single_apply]

@[simp] theorem classStructConst_unit_right [DecidableEq (ConjClassIndex k C)]
    (i l : ConjClassIndex k C) :
    classStructConst k C hdim hcomm i (unitConjClassIndex k C) l = if i = l then 1 else 0 := by
  simp only [classStructConst, conjClassSum_unitConjClassIndex, mul_one,
    ← conjClassSumBasis_apply k C hdim hcomm i, Module.Basis.repr_self, Finsupp.single_apply]

theorem classStructConst_comm (i j l : ConjClassIndex k C) :
    classStructConst k C hdim hcomm i j l = classStructConst k C hdim hcomm j i l := by
  simp only [classStructConst, mul_comm]

end ClassStructConst

section StructConstIntegrality

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  (hdim : TauCeti.globalDim C ≠ 0) (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
  [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]

/-- If `D : ℤ` clears the denominators of all `classStructConst ℂ C hdim hcomm i j l`, then every
central character value `centralElementChar ℂ S ((D : ℂ) • conjClassSum ℂ C hdim hcomm i)` is an
algebraic integer. -/
theorem isIntegral_conjClass_classStructConst_eigenvalue (D : ℤ)
    (hD : ∀ i j l : ConjClassIndex ℂ C,
      ∃ z : ℤ, (D : ℂ) * classStructConst ℂ C hdim hcomm i j l = (z : ℂ))
    (S : SimpleClasses C) (i : ConjClassIndex ℂ C) :
    _root_.IsIntegral ℤ
      (centralElementChar ℂ S ((D : ℂ) • conjClassSum ℂ C hdim hcomm i)) := by
  classical
  let φ : ConjClassIndex ℂ C → ℂ := fun j ↦
    centralElementChar ℂ S (conjClassSum ℂ C hdim hcomm j)
  let N : Submodule ℤ ℂ := Submodule.span ℤ (Set.range φ)
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have hmem : (1 : ℂ) ∈ N := by
      rw [← map_one (centralElementChar ℂ S), ← conjClassSum_unitConjClassIndex ℂ C hdim hcomm]
      exact Submodule.subset_span ⟨unitConjClassIndex ℂ C, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero hmem
  have hN_fg : N.FG := Submodule.fg_span (Set.finite_range φ)
  let x : ℂ := centralElementChar ℂ S ((D : ℂ) • conjClassSum ℂ C hdim hcomm i)
  refine _root_.isIntegral_of_smul_mem_submodule N hN_ne hN_fg x fun n hn ↦ ?_
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [smul_add]; exact N.add_mem ha hb)
    (fun r a _ ha ↦ by rw [smul_comm]; exact N.smul_mem r ha) hn
  rcases hy with ⟨j, rfl⟩
  change x * φ j ∈ N
  have hmul : x * φ j = centralElementChar ℂ S
      ((D : ℂ) • (conjClassSum ℂ C hdim hcomm i * conjClassSum ℂ C hdim hcomm j)) := by
    dsimp only [x, φ]
    rw [← map_mul, Algebra.smul_mul_assoc]
  rw [hmul, conjClassSum_mul, Finset.smul_sum, map_sum]
  refine N.sum_mem fun l _ ↦ ?_
  obtain ⟨z, hz⟩ := hD i j l
  rw [smul_smul, hz, map_smul, Int.cast_smul_eq_zsmul]
  exact N.smul_mem z (Submodule.subset_span ⟨l, rfl⟩)

end StructConstIntegrality

end CategoryTheory
