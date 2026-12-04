module

public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Root.Space
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
public import TauCeti.RepresentationTheory.Spin.Polarization.TypeB.Character
public import TauCeti.RepresentationTheory.Spin.Polarization.TypeD.Character

import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Type-D Chiral Characters, Weyl Product Formulas, and Vector-Weight Disjointness

This module formalizes the Type-D vector weight lattice, elementary formal character factors for
split even and odd orthogonal diagonal Cartan subalgebras, parity-homogeneous exterior bases and
Cartan weight-space decompositions of the chiral half-spin representations, exact chiral formal
characters and Weyl product factorizations in the dual Cartan group ring, and characteristic-zero
disjointness of full and chiral spin representations from modules with vector weights.

## Main declarations

- `TauCeti.typeDVectorWeightLattice`, `TauCeti.mem_typeDVectorWeightLattice_iff`,
  `TauCeti.lie_typeDDiagonalCartan_single`, `TauCeti.exists_mem_typeDVectorWeightLattice_standard`
- `TauCeti.typeDSpinCharFactorPlus`, `TauCeti.typeDSpinCharFactorMinus`,
  `TauCeti.typeBSpinCharFactorPlus`
- `TauCeti.SpinPolarizationData.evenExteriorBasis`, `TauCeti.SpinPolarizationData.oddExteriorBasis`
- `TauCeti.SpinPolarizationData.weightSpace_typeDSpinLieRep_eq_spinWeightSpace`,
  `TauCeti.SpinPolarizationData.genWeightSpace_typeDSpinLieRep_eq_spinWeightSpace`,
  `TauCeti.SpinPolarizationData.genWeightSpace_typeDSpinPlusLieRep_spinWeight`,
  `TauCeti.SpinPolarizationData.genWeightSpace_typeDSpinMinusLieRep_spinWeight`
- `TauCeti.SpinPolarizationData.formalCharacter_typeDSpinPlusLieRep`,
  `TauCeti.SpinPolarizationData.formalCharacter_typeDSpinMinusLieRep`,
  `TauCeti.SpinPolarizationData.formalCharacter_typeDSpinLieRep_eq_prod`,
  `TauCeti.SpinPolarizationData.formalCharacter_typeDSpinPlus_sub_spinMinus_eq_prod`,
  `TauCeti.SpinPolarizationData.formalCharacter_typeDSpinPlus_sub_spinMinus_eq_sign_smul_prod`,
  `TauCeti.SpinPolarizationData.formalCharacter_typeBSpinLieRep_eq_prod`
- `TauCeti.typeDWeightEquiv_spinWeight_notMem_typeDVectorWeightLattice`,
  `TauCeti.SpinPolarizationData.typeDSpinLieRep_lieModuleHom_eq_zero`,
  `TauCeti.SpinPolarizationData.typeDSpinPlusLieRep_lieModuleHom_eq_zero`,
  `TauCeti.SpinPolarizationData.typeDSpinMinusLieRep_lieModuleHom_eq_zero`,
  `TauCeti.SpinPolarizationData.isEmpty_lieModuleEquiv_typeDSpinLieRep`,
  `TauCeti.SpinPolarizationData.isEmpty_lieModuleEquiv_typeDSpinPlusLieRep`,
  `TauCeti.SpinPolarizationData.isEmpty_lieModuleEquiv_typeDSpinMinusLieRep`
-/

public section

open CliffordAlgebra LieModule Module

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w t

section VectorWeightLattice
variable (K : Type u) [CommRing K] (ι : Type v) [Fintype ι] [DecidableEq ι]

/-- The **Type-D vector weight lattice** in `Module.Dual K (typeDDiagonalCartan K ι)`: the
`ℤ`-submodule spanned by `typeDEpsilon i` (`i : ι`). -/
noncomputable def typeDVectorWeightLattice :
    Submodule ℤ (Module.Dual K (typeDDiagonalCartan K ι)) :=
  Submodule.span ℤ (Set.range (typeDEpsilon (K := K) (ι := ι)))

variable {K ι}

/-- Defining equation of `TauCeti.typeDVectorWeightLattice` as the `ℤ`-span of `typeDEpsilon`. -/
theorem typeDVectorWeightLattice_def :
    typeDVectorWeightLattice K ι =
      Submodule.span ℤ (Set.range (typeDEpsilon (K := K) (ι := ι))) :=
  (rfl)

/-- Transporting an integer tuple along `typeDWeightEquiv` yields the `ℤ`-linear combination of
`typeDEpsilon`. -/
theorem typeDWeightEquiv_intCast (m : ι → ℤ) :
    typeDWeightEquiv (K := K) (ι := ι) (fun i ↦ (m i : K)) = ∑ i, m i • typeDEpsilon i := by
  ext A
  simp [typeDEpsilon_apply, typeDWeightEquiv_apply, Finset.sum_apply, zsmul_eq_mul]

/-- Each coordinate functional `typeDEpsilon i` belongs to `typeDVectorWeightLattice K ι`. -/
@[simp]
theorem typeDEpsilon_mem_typeDVectorWeightLattice (i : ι) :
    typeDEpsilon i ∈ typeDVectorWeightLattice K ι :=
  Submodule.subset_span ⟨i, rfl⟩

/-- A functional on `typeDDiagonalCartan K ι` lies in `typeDVectorWeightLattice K ι` iff its
coordinates under `typeDWeightEquiv` are integers. -/
theorem mem_typeDVectorWeightLattice_iff {φ : Module.Dual K (typeDDiagonalCartan K ι)} :
    φ ∈ typeDVectorWeightLattice K ι ↔
      ∃ m : ι → ℤ, typeDWeightEquiv (K := K) (ι := ι) (fun i ↦ (m i : K)) = φ := by
  rw [typeDVectorWeightLattice_def]
  simp_rw [typeDWeightEquiv_intCast]
  exact Submodule.mem_span_range_iff_exists_fun ℤ

/-- Every element of `typeDDiagonalCartan K ι` acts on the `j`-th standard basis vector of
`ι ⊕ ι → K` with eigenvalue `typeDCoordinateWeight j`. -/
theorem lie_typeDDiagonalCartan_single (A : typeDDiagonalCartan K ι) (j : ι ⊕ ι) :
    ⁅A, Pi.single j (1 : K)⁆ = typeDCoordinateWeight j A • Pi.single j (1 : K) := by
  obtain ⟨d, rfl⟩ := (typeDDiagonalEquiv (K := K) (ι := ι)).surjective A
  have hd : typeDDiagonalMatrix d = Matrix.diagonal (typeDDiagonalValue d) :=
    Matrix.ext fun a b ↦ by rw [typeDDiagonalMatrix_apply, Matrix.diagonal_apply]
  rw [typeDCoordinateWeight_apply, LieSubalgebra.coe_bracket_of_module,
    LieSubalgebra.coe_bracket_of_module, coe_typeDDiagonalEquiv_apply, Matrix.lie_apply]
  simp only [hd, Matrix.diagonal_mulVec_single, Matrix.diagonal_apply_eq]
  rw [← smul_eq_mul, Pi.single_smul']

/-- Every signed coordinate weight `typeDCoordinateWeight j` belongs to
`typeDVectorWeightLattice K ι`. -/
@[simp]
theorem typeDCoordinateWeight_mem_typeDVectorWeightLattice (j : ι ⊕ ι) :
    typeDCoordinateWeight (K := K) j ∈ typeDVectorWeightLattice K ι := by
  rcases j with i | i <;> simp

end VectorWeightLattice

section StandardWeights
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- Over a field, the generalized weight spaces of `ι ⊕ ι → K` with respect to
`typeDDiagonalCartan K ι` are nonzero precisely at `typeDCoordinateWeight j`. -/
@[simp]
theorem genWeightSpace_typeDStandard_ne_bot_iff (χ : typeDDiagonalCartan K ι → K) :
    genWeightSpace (ι ⊕ ι → K) χ ≠ ⊥ ↔ ∃ j, (typeDCoordinateWeight j : _ → K) = χ := by
  refine (Pi.basisFun K (ι ⊕ ι)).genWeightSpace_ne_bot_iff_of_weight_basis
    (μ := typeDCoordinateWeight) (fun j A ↦ ?_) χ
  simpa only [Pi.basisFun_apply] using lie_typeDDiagonalCartan_single A j

/-- `typeDDiagonalCartan K ι` acts triangularizably on the standard Type-D module `ι ⊕ ι → K`. -/
instance instIsTriangularizableTypeDStandard :
    IsTriangularizable K (typeDDiagonalCartan K ι) (ι ⊕ ι → K) :=
  (Pi.basisFun K (ι ⊕ ι)).isTriangularizable_of_weight_basis
    (μ := typeDCoordinateWeight) fun j A ↦ by
      simpa only [Pi.basisFun_apply] using lie_typeDDiagonalCartan_single A j

/-- Every weight of the standard Type-D module `ι ⊕ ι → K` with respect to `typeDDiagonalCartan K ι`
lies in `typeDVectorWeightLattice K ι`. -/
theorem exists_mem_typeDVectorWeightLattice_standard
    (χ : Weight K (typeDDiagonalCartan K ι) (ι ⊕ ι → K)) :
    ∃ φ ∈ typeDVectorWeightLattice K ι, ⇑φ = ⇑χ := by
  obtain ⟨j, hj⟩ := (genWeightSpace_typeDStandard_ne_bot_iff (χ : _ → K)).mp
    (Weight.genWeightSpace_ne_bot _ χ)
  exact ⟨_, typeDCoordinateWeight_mem_typeDVectorWeightLattice j, hj⟩

end StandardWeights

section SpinCharFactors

variable (K : Type u) [CommRing K] [Invertible (2 : K)] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The positive elementary formal character factor `e^{½εᵢ} + e^{-½εᵢ}` on
`typeDDiagonalCartan K ι` at coordinate `i`. -/
noncomputable def typeDSpinCharFactorPlus (i : ι) :
    AddMonoidAlgebra ℤ (Module.Dual K (typeDDiagonalCartan K ι)) :=
  AddMonoidAlgebra.single ((⅟(2 : K)) • typeDEpsilon i) (1 : ℤ) +
    AddMonoidAlgebra.single (-(⅟(2 : K)) • typeDEpsilon i) (1 : ℤ)

/-- Defining equation for `TauCeti.typeDSpinCharFactorPlus`. -/
theorem typeDSpinCharFactorPlus_def (i : ι) :
    typeDSpinCharFactorPlus K i =
      AddMonoidAlgebra.single ((⅟(2 : K)) • typeDEpsilon i) (1 : ℤ) +
        AddMonoidAlgebra.single (-(⅟(2 : K)) • typeDEpsilon i) (1 : ℤ) :=
  (rfl)

/-- The chiral supercharacter elementary factor `e^{-½εᵢ} - e^{½εᵢ}` on `typeDDiagonalCartan K ι`
at coordinate `i`. -/
noncomputable def typeDSpinCharFactorMinus (i : ι) :
    AddMonoidAlgebra ℤ (Module.Dual K (typeDDiagonalCartan K ι)) :=
  AddMonoidAlgebra.single (-(⅟(2 : K)) • typeDEpsilon i) (1 : ℤ) -
    AddMonoidAlgebra.single ((⅟(2 : K)) • typeDEpsilon i) (1 : ℤ)

/-- Defining equation for `TauCeti.typeDSpinCharFactorMinus`. -/
theorem typeDSpinCharFactorMinus_def (i : ι) :
    typeDSpinCharFactorMinus K i =
      AddMonoidAlgebra.single (-(⅟(2 : K)) • typeDEpsilon i) (1 : ℤ) -
        AddMonoidAlgebra.single ((⅟(2 : K)) • typeDEpsilon i) (1 : ℤ) :=
  (rfl)

/-- The positive elementary formal character factor `e^{½ε_{B, i}} + e^{-½ε_{B, i}}` on
`typeBDiagonalCartan K ι` at coordinate `i`. -/
noncomputable def typeBSpinCharFactorPlus (i : ι) :
    AddMonoidAlgebra ℤ (Module.Dual K (typeBDiagonalCartan K ι)) :=
  AddMonoidAlgebra.single ((⅟(2 : K)) • typeBEpsilon i) (1 : ℤ) +
    AddMonoidAlgebra.single (-(⅟(2 : K)) • typeBEpsilon i) (1 : ℤ)

/-- Defining equation for `TauCeti.typeBSpinCharFactorPlus`. -/
theorem typeBSpinCharFactorPlus_def (i : ι) :
    typeBSpinCharFactorPlus K i =
      AddMonoidAlgebra.single ((⅟(2 : K)) • typeBEpsilon i) (1 : ℤ) +
        AddMonoidAlgebra.single (-(⅟(2 : K)) • typeBEpsilon i) (1 : ℤ) :=
  (rfl)

private theorem spinWeight_linearEquiv_eq_sum {E : Type*} [AddCommGroup E] [Module K E]
    (Φ : (ι → K) →ₗ[K] E) (ε : ι → E)
    (hΦ : ∀ μ : ι → K, Φ μ = ∑ i, μ i • ε i) (s : Finset ι) :
    Φ (spinWeight K s) =
      (∑ i ∈ s, (⅟(2 : K)) • ε i) + ∑ i ∈ sᶜ, (-(⅟(2 : K)) • ε i) := by
  rw [hΦ, ← Finset.sum_add_sum_compl s]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [spinWeight_of_mem hi]
  · exact Finset.sum_congr rfl fun i hi ↦ by
      rw [spinWeight_of_notMem (Finset.mem_compl.mp hi), neg_smul]

private theorem prod_single_spinWeight_eq_sum {E : Type*} [AddCommGroup E] [Module K E]
    (Φ : (ι → K) →ₗ[K] E) (ε : ι → E) (hΦ : ∀ μ : ι → K, Φ μ = ∑ i, μ i • ε i) (η : ℤ) :
    ∏ i : ι, (AddMonoidAlgebra.single ((⅟(2 : K)) • ε i) η +
      AddMonoidAlgebra.single (-(⅟(2 : K)) • ε i) (1 : ℤ)) =
      ∑ s : Finset ι, AddMonoidAlgebra.single (Φ (spinWeight K s)) (η ^ s.card) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.single_mul_single, ← Finset.compl_eq_univ_sdiff,
    spinWeight_linearEquiv_eq_sum K Φ ε hΦ s]
  simp only [Finset.prod_const, one_pow, mul_one]

private theorem prod_single_typeDEpsilon_eq_sum (η : ℤ) :
    ∏ i : ι, (AddMonoidAlgebra.single ((⅟(2 : K)) • typeDEpsilon (K := K) i) η +
      AddMonoidAlgebra.single (-(⅟(2 : K)) • typeDEpsilon (K := K) i) (1 : ℤ)) =
      ∑ s : Finset ι,
        AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) (η ^ s.card) :=
  prod_single_spinWeight_eq_sum K (typeDWeightEquiv (K := K) (ι := ι)).toLinearMap
    (typeDEpsilon (K := K) (ι := ι)) (fun _ ↦ by ext A; simp) η

private theorem prod_typeBSpinCharFactorPlus_eq_sum :
    ∏ i : ι, typeBSpinCharFactorPlus K (ι := ι) i =
      ∑ s : Finset ι, AddMonoidAlgebra.single (typeBWeightEquiv (spinWeight K s)) (1 : ℤ) := by
  simp_rw [typeBSpinCharFactorPlus_def]
  simpa only [one_pow, LinearEquiv.coe_coe] using prod_single_spinWeight_eq_sum K
    (typeBWeightEquiv (K := K) (ι := ι)).toLinearMap
    (typeBEpsilon (K := K) (ι := ι)) (fun _ ↦ by ext A; simp) 1

end SpinCharFactors

namespace SpinPolarizationData

section ChiralBasis

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K P.W)

private noncomputable def parityExteriorBasis (j : ZMod 2) (N : Submodule K (ExteriorAlgebra K P.W))
    (hN : N = evenOdd (0 : QuadraticForm K P.W) j) {p : Finset ι → Prop}
    (hp : ∀ t : Finset ι, p t ↔ (t.card : ZMod 2) = j) :
    Module.Basis {s : Finset ι // p s} K N :=
  Module.Basis.mk
    (v := fun s ↦ ⟨b.ExteriorAlgebra s.1, by
      rw [hN, ← (hp s.1).mp s.2]; exact b.exteriorAlgebra_mem_evenOdd_card s.1⟩)
    (LinearIndependent.of_comp N.subtype
      (b.ExteriorAlgebra.linearIndependent.comp _ Subtype.val_injective))
    (fun x _ ↦ by
      have hx : x.1 ∈ evenOdd (0 : QuadraticForm K P.W) j := hN ▸ x.2
      rw [b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero] at hx
      have hcomb := b.ExteriorAlgebra.linearCombination_repr x.1
      rw [Finsupp.linearCombination_apply] at hcomb
      have hmem : (x : ExteriorAlgebra K P.W) ∈
          ((Submodule.span K (Set.range fun s : {s : Finset ι // p s} ↦
            (⟨b.ExteriorAlgebra s.1, by
              rw [hN, ← (hp s.1).mp s.2]; exact b.exteriorAlgebra_mem_evenOdd_card s.1⟩ : N))).map
            N.subtype) := by
        rw [Submodule.map_span, ← Set.range_comp]
        change (x : ExteriorAlgebra K P.W) ∈
          Submodule.span K (Set.range fun s : {s : Finset ι // p s} ↦ b.ExteriorAlgebra s.1)
        rw [← hcomb]
        refine Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ ?_
        have htp : p t := (hp t).mpr <| by
          by_contra hne; exact Finsupp.mem_support_iff.mp ht (hx t hne)
        exact Submodule.subset_span ⟨⟨t, htp⟩, rfl⟩
      rcases hmem with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy)

/-- The explicit `K`-basis of `spinPlus Q P` indexed by the even-cardinality subsets of `ι`. -/
noncomputable def evenExteriorBasis :
    Module.Basis {s : Finset ι // Even s.card} K (spinPlus Q P) :=
  parityExteriorBasis P b 0 (spinPlus Q P) (spinPlus_def P)
    (fun _ ↦ ZMod.natCast_eq_zero_iff_even.symm)

/-- Coercing `P.evenExteriorBasis b s` to `ExteriorAlgebra K P.W` yields `b.ExteriorAlgebra s.1`. -/
@[simp, grind =]
theorem coe_evenExteriorBasis_apply (s : {s : Finset ι // Even s.card}) :
    (P.evenExteriorBasis b s : ExteriorAlgebra K P.W) = b.ExteriorAlgebra s.1 := by
  simp [evenExteriorBasis, parityExteriorBasis]

/-- The explicit `K`-basis of `spinMinus Q P` indexed by the odd-cardinality subsets of `ι`. -/
noncomputable def oddExteriorBasis :
    Module.Basis {s : Finset ι // Odd s.card} K (spinMinus Q P) :=
  parityExteriorBasis P b 1 (spinMinus Q P) (spinMinus_def P)
    (fun _ ↦ ZMod.natCast_eq_one_iff_odd.symm)

/-- Coercing `P.oddExteriorBasis b s` to `ExteriorAlgebra K P.W` yields `b.ExteriorAlgebra s.1`. -/
@[simp, grind =]
theorem coe_oddExteriorBasis_apply (s : {s : Finset ι // Odd s.card}) :
    (P.oddExteriorBasis b s : ExteriorAlgebra K P.W) = b.ExteriorAlgebra s.1 := by
  simp [oddExteriorBasis, parityExteriorBasis]

end ChiralBasis

section ChiralWeightsAndCharacters

variable {K : Type u} [Field K] [Invertible (2 : K)] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K P.W)

/-- On `ExteriorAlgebra K P.W`, the honest Cartan weight space at `typeDWeightEquiv χ` equals
`spinWeightSpace Q P b χ`. -/
theorem weightSpace_typeDSpinLieRep_eq_spinWeightSpace (hline : P.line = ⊥) (χ : ι → K) :
    let _ := LieRingModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    let _ := LieModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    (weightSpace (ExteriorAlgebra K P.W)
      (typeDWeightEquiv χ : typeDDiagonalCartan K ι → K)).toSubmodule =
        spinWeightSpace Q P b χ := by
  intro _ _
  ext x
  rw [LieSubmodule.mem_toSubmodule, mem_weightSpace, mem_spinWeightSpace_iff]
  constructor
  · intro hx i
    have hi := hx (typeDDiagonalCartanBasis (K := K) (ι := ι) i)
    rw [LieSubalgebra.coe_bracket_of_module, LieRingModule.compLieHom_apply,
      P.typeDSpinLieRep_apply, P.typeDQuadraticEquiv_typeDDiagonalCartanBasis b hline] at hi
    simpa [Pi.single_apply] using hi
  · intro hx
    let lhs : typeDDiagonalCartan K ι →ₗ[K] ExteriorAlgebra K P.W :=
      { toFun := fun A ↦ ⁅A, x⁆
        map_add' := fun A B ↦ add_lie A B x
        map_smul' := fun c A ↦ smul_lie c A x }
    let rhs := (typeDWeightEquiv (K := K) χ).smulRight x
    have h : lhs = rhs := (typeDDiagonalCartanBasis (K := K) (ι := ι)).ext fun i ↦ by
      simp only [lhs, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LieSubalgebra.coe_bracket_of_module, LieRingModule.compLieHom_apply,
        P.typeDSpinLieRep_apply, P.typeDQuadraticEquiv_typeDDiagonalCartanBasis b hline]
      simpa [rhs, Pi.single_apply] using hx i
    exact LinearMap.congr_fun h

/-- On `ExteriorAlgebra K P.W`, the generalized Cartan weight space at `typeDWeightEquiv χ` agrees
with `spinWeightSpace Q P b χ`. -/
theorem genWeightSpace_typeDSpinLieRep_eq_spinWeightSpace (hline : P.line = ⊥) (χ : ι → K) :
    let _ := LieRingModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    let _ := LieModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    (genWeightSpace (ExteriorAlgebra K P.W)
      (typeDWeightEquiv χ : typeDDiagonalCartan K ι → K)).toSubmodule =
        spinWeightSpace Q P b χ := by
  intro _ _
  rw [b.ExteriorAlgebra.genWeightSpace_eq_weightSpace_of_weight_basis
    (μ := fun s ↦ typeDWeightEquiv (spinWeight K s))
    (fun s A ↦ P.typeDSpinLieRep_apply_cartan_exteriorBasis b hline A s)]
  exact P.weightSpace_typeDSpinLieRep_eq_spinWeightSpace b hline χ

/-- Each sign-vector generalized weight space of `ExteriorAlgebra K P.W` is the line spanned by the
corresponding exterior basis vector. -/
@[simp]
theorem genWeightSpace_typeDSpinLieRep_spinWeight (hline : P.line = ⊥) (s : Finset ι) :
    let _ := LieRingModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    let _ := LieModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    (genWeightSpace (ExteriorAlgebra K P.W)
      (typeDWeightEquiv (spinWeight K s) : typeDDiagonalCartan K ι → K)).toSubmodule =
        K ∙ b.ExteriorAlgebra s := by
  intro _ _
  rw [P.genWeightSpace_typeDSpinLieRep_eq_spinWeightSpace b hline]
  exact spinWeightSpace_spinWeight P b s

/-- Every element of `typeDDiagonalCartan K ι` acts diagonally on `P.evenExteriorBasis b s` by
`typeDWeightEquiv (spinWeight K s.1)`. -/
theorem typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis
    (hline : P.line = ⊥) (A : typeDDiagonalCartan K ι) (s : {s : Finset ι // Even s.card}) :
    P.typeDSpinPlusLieRep b hline (A : LieAlgebra.Orthogonal.typeD ι K)
        (P.evenExteriorBasis b s) =
      typeDWeightEquiv (spinWeight K s.1) A • P.evenExteriorBasis b s := by
  apply Subtype.ext
  rw [P.coe_typeDSpinPlusLieRep_apply b hline, SetLike.val_smul, P.coe_evenExteriorBasis_apply,
    P.typeDSpinLieRep_apply_cartan_exteriorBasis b hline]

/-- Every element of `typeDDiagonalCartan K ι` acts diagonally on `P.oddExteriorBasis b s` by
`typeDWeightEquiv (spinWeight K s.1)`. -/
theorem typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis
    (hline : P.line = ⊥) (A : typeDDiagonalCartan K ι) (s : {s : Finset ι // Odd s.card}) :
    P.typeDSpinMinusLieRep b hline (A : LieAlgebra.Orthogonal.typeD ι K)
        (P.oddExteriorBasis b s) =
      typeDWeightEquiv (spinWeight K s.1) A • P.oddExteriorBasis b s := by
  apply Subtype.ext
  rw [P.coe_typeDSpinMinusLieRep_apply b hline, SetLike.val_smul, P.coe_oddExteriorBasis_apply,
    P.typeDSpinLieRep_apply_cartan_exteriorBasis b hline]

/-- On `spinPlus Q P`, generalized and honest Cartan weight spaces coincide at every `χ`. -/
theorem genWeightSpace_typeDSpinPlusLieRep_eq_weightSpace
    (hline : P.line = ⊥) (χ : typeDDiagonalCartan K ι → K) :
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    genWeightSpace (spinPlus Q P) χ = weightSpace (spinPlus Q P) χ := by
  intro _ _
  exact (P.evenExteriorBasis b).genWeightSpace_eq_weightSpace_of_weight_basis
    (μ := fun s ↦ typeDWeightEquiv (spinWeight K s.1))
    (fun s A ↦ P.typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis b hline A s) χ

/-- On `spinPlus Q P`, the honest Cartan weight space at `typeDWeightEquiv (spinWeight K s.1)` is
the `1`-dimensional line spanned by `P.evenExteriorBasis b s`. -/
@[simp]
theorem weightSpace_typeDSpinPlusLieRep_spinWeight
    (hline : P.line = ⊥) (s : {s : Finset ι // Even s.card}) :
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    (weightSpace (spinPlus Q P)
      (typeDWeightEquiv (spinWeight K s.1) : typeDDiagonalCartan K ι → K)).toSubmodule =
        K ∙ P.evenExteriorBasis b s := by
  intro _ _
  refine (P.evenExteriorBasis b).weightSpace_eq_span_singleton_of_weight_basis
    (μ := fun t ↦ typeDWeightEquiv (spinWeight K t.1))
    (fun t A ↦ P.typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis b hline A t) ?_ s
  exact fun _ _ h ↦ Subtype.ext (spinWeight_injective (typeDWeightEquiv.injective h))

/-- On `spinPlus Q P`, the generalized Cartan weight space at `typeDWeightEquiv (spinWeight K s.1)`
is the `1`-dimensional line spanned by `P.evenExteriorBasis b s`. -/
@[simp]
theorem genWeightSpace_typeDSpinPlusLieRep_spinWeight
    (hline : P.line = ⊥) (s : {s : Finset ι // Even s.card}) :
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    (genWeightSpace (spinPlus Q P)
      (typeDWeightEquiv (spinWeight K s.1) : typeDDiagonalCartan K ι → K)).toSubmodule =
        K ∙ P.evenExteriorBasis b s := by
  intro _ _
  rw [P.genWeightSpace_typeDSpinPlusLieRep_eq_weightSpace b hline]
  exact P.weightSpace_typeDSpinPlusLieRep_spinWeight b hline s

/-- The generalized Cartan weight space of `spinPlus Q P` at `χ` is nonzero iff `χ` is
`typeDWeightEquiv (spinWeight K s.1)` for an even-cardinality subset `s` of `ι`. -/
@[simp]
theorem genWeightSpace_typeDSpinPlusLieRep_ne_bot_iff
    (hline : P.line = ⊥) (χ : typeDDiagonalCartan K ι → K) :
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    genWeightSpace (spinPlus Q P) χ ≠ ⊥ ↔
      ∃ s : {s : Finset ι // Even s.card},
        (typeDWeightEquiv (spinWeight K s.1) : typeDDiagonalCartan K ι → K) = χ := by
  intro _ _
  exact (P.evenExteriorBasis b).genWeightSpace_ne_bot_iff_of_weight_basis
    (μ := fun s ↦ typeDWeightEquiv (spinWeight K s.1))
    (fun s A ↦ P.typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis b hline A s) χ

/-- Outside `typeDWeightEquiv '' (spinWeight K '' {s | Even s.card})`, the generalized Cartan weight
space of `spinPlus Q P` vanishes. -/
theorem genWeightSpace_typeDSpinPlusLieRep_eq_bot_of_notMem
    (hline : P.line = ⊥) {φ : Module.Dual K (typeDDiagonalCartan K ι)}
    (hφ : φ ∉ typeDWeightEquiv '' (spinWeight K '' {s : Finset ι | Even s.card})) :
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    genWeightSpace (spinPlus Q P) (φ : typeDDiagonalCartan K ι → K) = ⊥ := by
  intro _ _
  by_contra hne
  obtain ⟨s, hs⟩ := (P.genWeightSpace_typeDSpinPlusLieRep_ne_bot_iff b hline φ).mp hne
  exact hφ ⟨spinWeight K s.1, ⟨s.1, s.2, rfl⟩, DFunLike.coe_injective hs⟩

/-- On `spinMinus Q P`, generalized and honest Cartan weight spaces coincide at every `χ`. -/
theorem genWeightSpace_typeDSpinMinusLieRep_eq_weightSpace
    (hline : P.line = ⊥) (χ : typeDDiagonalCartan K ι → K) :
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    genWeightSpace (spinMinus Q P) χ = weightSpace (spinMinus Q P) χ := by
  intro _ _
  exact (P.oddExteriorBasis b).genWeightSpace_eq_weightSpace_of_weight_basis
    (μ := fun s ↦ typeDWeightEquiv (spinWeight K s.1))
    (fun s A ↦ P.typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis b hline A s) χ

/-- On `spinMinus Q P`, the honest Cartan weight space at `typeDWeightEquiv (spinWeight K s.1)` is
the `1`-dimensional line spanned by `P.oddExteriorBasis b s`. -/
@[simp]
theorem weightSpace_typeDSpinMinusLieRep_spinWeight
    (hline : P.line = ⊥) (s : {s : Finset ι // Odd s.card}) :
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    (weightSpace (spinMinus Q P)
      (typeDWeightEquiv (spinWeight K s.1) : typeDDiagonalCartan K ι → K)).toSubmodule =
        K ∙ P.oddExteriorBasis b s := by
  intro _ _
  refine (P.oddExteriorBasis b).weightSpace_eq_span_singleton_of_weight_basis
    (μ := fun t ↦ typeDWeightEquiv (spinWeight K t.1))
    (fun t A ↦ P.typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis b hline A t) ?_ s
  exact fun _ _ h ↦ Subtype.ext (spinWeight_injective (typeDWeightEquiv.injective h))

/-- On `spinMinus Q P`, the generalized Cartan weight space at `typeDWeightEquiv (spinWeight K s.1)`
is the `1`-dimensional line spanned by `P.oddExteriorBasis b s`. -/
@[simp]
theorem genWeightSpace_typeDSpinMinusLieRep_spinWeight
    (hline : P.line = ⊥) (s : {s : Finset ι // Odd s.card}) :
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    (genWeightSpace (spinMinus Q P)
      (typeDWeightEquiv (spinWeight K s.1) : typeDDiagonalCartan K ι → K)).toSubmodule =
        K ∙ P.oddExteriorBasis b s := by
  intro _ _
  rw [P.genWeightSpace_typeDSpinMinusLieRep_eq_weightSpace b hline]
  exact P.weightSpace_typeDSpinMinusLieRep_spinWeight b hline s

/-- The generalized Cartan weight space of `spinMinus Q P` at `χ` is nonzero iff `χ` is
`typeDWeightEquiv (spinWeight K s.1)` for an odd-cardinality subset `s` of `ι`. -/
@[simp]
theorem genWeightSpace_typeDSpinMinusLieRep_ne_bot_iff
    (hline : P.line = ⊥) (χ : typeDDiagonalCartan K ι → K) :
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    genWeightSpace (spinMinus Q P) χ ≠ ⊥ ↔
      ∃ s : {s : Finset ι // Odd s.card},
        (typeDWeightEquiv (spinWeight K s.1) : typeDDiagonalCartan K ι → K) = χ := by
  intro _ _
  exact (P.oddExteriorBasis b).genWeightSpace_ne_bot_iff_of_weight_basis
    (μ := fun s ↦ typeDWeightEquiv (spinWeight K s.1))
    (fun s A ↦ P.typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis b hline A s) χ

/-- Outside `typeDWeightEquiv '' (spinWeight K '' {s | Odd s.card})`, the generalized Cartan weight
space of `spinMinus Q P` vanishes. -/
theorem genWeightSpace_typeDSpinMinusLieRep_eq_bot_of_notMem
    (hline : P.line = ⊥) {φ : Module.Dual K (typeDDiagonalCartan K ι)}
    (hφ : φ ∉ typeDWeightEquiv '' (spinWeight K '' {s : Finset ι | Odd s.card})) :
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    genWeightSpace (spinMinus Q P) (φ : typeDDiagonalCartan K ι → K) = ⊥ := by
  intro _ _
  by_contra hne
  obtain ⟨s, hs⟩ := (P.genWeightSpace_typeDSpinMinusLieRep_ne_bot_iff b hline φ).mp hne
  exact hφ ⟨spinWeight K s.1, ⟨s.1, s.2, rfl⟩, DFunLike.coe_injective hs⟩

/-- The formal character of `spinPlus Q P` is the sum of `e^{Φ_D(σ_s)}` over all even-cardinality
subsets `s ⊆ ι`. -/
theorem formalCharacter_typeDSpinPlusLieRep (hline : P.line = ⊥) :
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := Module.Finite.of_basis (P.evenExteriorBasis b)
    let _ := (P.evenExteriorBasis b).linearWeights_of_weight_basis
      (fun s A ↦ P.typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis b hline A s)
    formalCharacter K (typeDDiagonalCartan K ι) (spinPlus Q P) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ Even s.card),
        AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) (1 : ℤ) := by
  intro _ _ _ _
  rw [(P.evenExteriorBasis b).formalCharacter_eq_sum_single_of_weight_basis
    (fun s A ↦ P.typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis b hline A s)]
  exact (Finset.sum_subtype (Finset.univ.filter fun s : Finset ι ↦ Even s.card)
    (fun _ ↦ by simp)
    (fun s ↦ AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) (1 : ℤ))).symm

/-- The formal character of `spinMinus Q P` is the sum of `e^{Φ_D(σ_s)}` over all odd-cardinality
subsets `s ⊆ ι`. -/
theorem formalCharacter_typeDSpinMinusLieRep (hline : P.line = ⊥) :
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := Module.Finite.of_basis (P.oddExteriorBasis b)
    let _ := (P.oddExteriorBasis b).linearWeights_of_weight_basis
      (fun s A ↦ P.typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis b hline A s)
    formalCharacter K (typeDDiagonalCartan K ι) (spinMinus Q P) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ Odd s.card),
        AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) (1 : ℤ) := by
  intro _ _ _ _
  rw [(P.oddExteriorBasis b).formalCharacter_eq_sum_single_of_weight_basis
    (fun s A ↦ P.typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis b hline A s)]
  exact (Finset.sum_subtype (Finset.univ.filter fun s : Finset ι ↦ Odd s.card)
    (fun _ ↦ by simp)
    (fun s ↦ AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) (1 : ℤ))).symm

/-- **Chiral formal character sum law**: `ch(S⁺) + ch(S⁻) = ch(S)`. -/
theorem formalCharacter_typeDSpinPlusLieRep_add_spinMinusLieRep (hline : P.line = ⊥) :
    let _ := LieRingModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    let _ := LieModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    let _ := Module.Finite.of_basis b.ExteriorAlgebra
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := Module.Finite.of_basis (P.evenExteriorBasis b)
    let _ := (P.evenExteriorBasis b).linearWeights_of_weight_basis
      (fun s A ↦ P.typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis b hline A s)
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := Module.Finite.of_basis (P.oddExteriorBasis b)
    let _ := (P.oddExteriorBasis b).linearWeights_of_weight_basis
      (fun s A ↦ P.typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis b hline A s)
    formalCharacter K (typeDDiagonalCartan K ι) (spinPlus Q P) +
        formalCharacter K (typeDDiagonalCartan K ι) (spinMinus Q P) =
      formalCharacter K (typeDDiagonalCartan K ι) (ExteriorAlgebra K P.W) := by
  intro _ _ _ _ _ _ _ _ _ _ _
  rw [P.formalCharacter_typeDSpinPlusLieRep b hline,
    P.formalCharacter_typeDSpinMinusLieRep b hline,
    P.formalCharacter_typeDSpinLieRep b hline]
  have hodd : Finset.univ.filter (fun s : Finset ι ↦ Odd s.card) =
      Finset.univ.filter (fun s : Finset ι ↦ ¬ Even s.card) := by
    ext s; simp [Nat.not_even_iff_odd]
  rw [hodd]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset ι ↦ Even s.card) _

/-- **Weyl product factorization of the Type-D spinor character**:
`ch(S) = ∏ i : ι, (e^{½εᵢ} + e^{-½εᵢ})`. -/
theorem formalCharacter_typeDSpinLieRep_eq_prod (hline : P.line = ⊥) :
    let _ := LieRingModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    let _ := LieModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    let _ := Module.Finite.of_basis b.ExteriorAlgebra
    formalCharacter K (typeDDiagonalCartan K ι) (ExteriorAlgebra K P.W) =
      ∏ i : ι, typeDSpinCharFactorPlus K i := by
  intro _ _ _
  rw [P.formalCharacter_typeDSpinLieRep b hline]
  simp_rw [typeDSpinCharFactorPlus_def]
  simpa only [one_pow] using (prod_single_typeDEpsilon_eq_sum K (ι := ι) 1).symm

/-- **Weyl product factorization of the chiral supercharacter**:
`ch(S⁺) - ch(S⁻) = ∏ i : ι, (e^{-½εᵢ} - e^{½εᵢ})`. -/
theorem formalCharacter_typeDSpinPlus_sub_spinMinus_eq_prod (hline : P.line = ⊥) :
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := Module.Finite.of_basis (P.evenExteriorBasis b)
    let _ := (P.evenExteriorBasis b).linearWeights_of_weight_basis (fun s A ↦
      P.typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis b hline A s)
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := Module.Finite.of_basis (P.oddExteriorBasis b)
    let _ := (P.oddExteriorBasis b).linearWeights_of_weight_basis (fun s A ↦
      P.typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis b hline A s)
    formalCharacter K (typeDDiagonalCartan K ι) (spinPlus Q P) -
        formalCharacter K (typeDDiagonalCartan K ι) (spinMinus Q P) =
      ∏ i : ι, typeDSpinCharFactorMinus K i := by
  intro _ _ _ _ _ _ _ _
  rw [P.formalCharacter_typeDSpinPlusLieRep b hline, P.formalCharacter_typeDSpinMinusLieRep b hline]
  have hprod : ∏ i : ι, typeDSpinCharFactorMinus K (ι := ι) i =
      ∑ s : Finset ι,
        AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) ((-1 : ℤ) ^ s.card) := by
    have hrew (i : ι) : typeDSpinCharFactorMinus K (ι := ι) i =
        AddMonoidAlgebra.single ((⅟(2 : K)) • typeDEpsilon i) (-1 : ℤ) +
          AddMonoidAlgebra.single (-(⅟(2 : K)) • typeDEpsilon i) (1 : ℤ) := by
      rw [typeDSpinCharFactorMinus_def, AddMonoidAlgebra.single_neg, sub_eq_neg_add]
    simp_rw [hrew]; exact prod_single_typeDEpsilon_eq_sum K (ι := ι) (-1)
  rw [hprod]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset ι))
    (fun s : Finset ι ↦ Even s.card)
    (fun s ↦ AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) ((-1 : ℤ) ^ s.card))
  rw [← hpart]
  have heven : (∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ Even s.card),
      AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) ((-1 : ℤ) ^ s.card)) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ Even s.card),
        AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) (1 : ℤ) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.neg_one_pow]
  have hodd : (∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ ¬ Even s.card),
      AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) ((-1 : ℤ) ^ s.card)) =
      -(∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ Odd s.card),
        AddMonoidAlgebra.single (typeDWeightEquiv (spinWeight K s)) (1 : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr (by ext s; simp [Nat.not_even_iff_odd]) fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2.neg_one_pow, AddMonoidAlgebra.single_neg]
  rw [heven, hodd, sub_eq_add_neg]

/-- **Signed Weyl denominator form of the chiral supercharacter**:
`ch(S⁺) - ch(S⁻) = (-1)^{|ι|} • ∏ i : ι, (e^{½εᵢ} - e^{-½εᵢ})`. -/
theorem formalCharacter_typeDSpinPlus_sub_spinMinus_eq_sign_smul_prod (hline : P.line = ⊥) :
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := Module.Finite.of_basis (P.oddExteriorBasis b)
    let _ := (P.oddExteriorBasis b).linearWeights_of_weight_basis (fun s A ↦
      P.typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis b hline A s)
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := Module.Finite.of_basis (P.evenExteriorBasis b)
    let _ := (P.evenExteriorBasis b).linearWeights_of_weight_basis (fun s A ↦
      P.typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis b hline A s)
    formalCharacter K (typeDDiagonalCartan K ι) (spinPlus Q P) -
        formalCharacter K (typeDDiagonalCartan K ι) (spinMinus Q P) =
      (-1 : ℤ) ^ Fintype.card ι •
        ∏ i : ι,
          (AddMonoidAlgebra.single ((⅟(2 : K)) • typeDEpsilon i) (1 : ℤ) -
            AddMonoidAlgebra.single (-(⅟(2 : K)) • typeDEpsilon i) (1 : ℤ)) := by
  intro _ _ _ _ _ _ _ _
  rw [P.formalCharacter_typeDSpinPlus_sub_spinMinus_eq_prod b hline]
  have hfac (i : ι) : typeDSpinCharFactorMinus K (ι := ι) i =
      -(AddMonoidAlgebra.single ((⅟(2 : K)) • typeDEpsilon i) (1 : ℤ) -
        AddMonoidAlgebra.single (-(⅟(2 : K)) • typeDEpsilon i) (1 : ℤ)) := by
    rw [typeDSpinCharFactorMinus_def, neg_sub]
  simp_rw [hfac, Finset.prod_neg, Finset.card_univ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- **Weyl product factorization of the Type-B spinor character**: for an odd polarization with unit
remainder vector `z ∈ P.line` (`Q z = 1`), `ch_B(S) = ∏ i : ι, (e^{½ε_{B, i}} + e^{-½ε_{B, i}})`. -/
theorem formalCharacter_typeBSpinLieRep_eq_prod (z : P.line) (hz : Q (z : V) = 1) :
    let _ := LieRingModule.compLieHom (ExteriorAlgebra K P.W) (P.typeBSpinLieRep b z hz)
    let _ := LieModule.compLieHom (ExteriorAlgebra K P.W) (P.typeBSpinLieRep b z hz)
    let _ := Module.Finite.of_basis b.ExteriorAlgebra
    formalCharacter K (typeBDiagonalCartan K ι) (ExteriorAlgebra K P.W) =
      ∏ i : ι, typeBSpinCharFactorPlus K i := by
  intro _ _ _
  rw [P.formalCharacter_typeBSpinLieRep b z hz, prod_typeBSpinCharFactorPlus_eq_sum]

end ChiralWeightsAndCharacters

end SpinPolarizationData

/-- In characteristic zero and positive rank (`Nonempty ι`), no half-integral spin weight
`typeDWeightEquiv (spinWeight K s)` belongs to `typeDVectorWeightLattice K ι`. -/
@[simp]
theorem typeDWeightEquiv_spinWeight_notMem_typeDVectorWeightLattice {K : Type u} [Field K]
    [CharZero K] [Invertible (2 : K)] {ι : Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (s : Finset ι) :
    typeDWeightEquiv (K := K) (ι := ι) (spinWeight K s) ∉ typeDVectorWeightLattice K ι := by
  rw [mem_typeDVectorWeightLattice_iff]
  rintro ⟨m, hm⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : ((m i + m i : ℤ) : K) = spinWeight K s i + spinWeight K s i := by
    rw [Int.cast_add, ← congrFun (typeDWeightEquiv.injective hm) i]
  by_cases his : i ∈ s
  · rw [spinWeight_add_self_of_mem his] at hi
    have htwo : m i + m i = 1 := by exact_mod_cast hi
    omega
  · rw [spinWeight_add_self_of_notMem his] at hi
    have htwo : m i + m i = -1 := by exact_mod_cast hi
    omega

namespace SpinPolarizationData

section VectorDisjointness

variable {K : Type u} [Field K] [CharZero K] [Invertible (2 : K)]
  {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [Fintype ι] [LinearOrder ι] [Nonempty ι] (b : Module.Basis ι K P.W)
  {M : Type t} [AddCommGroup M] [Module K M]
  [LieRingModule (LieAlgebra.Orthogonal.typeD ι K) M]
  [LieModule K (LieAlgebra.Orthogonal.typeD ι K) M]

private theorem lieModuleHom_eq_zero_of_spinWeight_basis {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (LieAlgebra.Orthogonal.typeD ι K) N]
    [LieModule K (LieAlgebra.Orthogonal.typeD ι K) N]
    {α : Type*} (bN : Module.Basis α K N) (idx : α → Finset ι)
    (hmem : ∀ a : α, bN a ∈ genWeightSpace N
      (typeDWeightEquiv (spinWeight K (idx a)) : typeDDiagonalCartan K ι → K))
    (hM : ∀ χ : Weight K (typeDDiagonalCartan K ι) M,
      ∃ φ ∈ typeDVectorWeightLattice K ι, ⇑φ = ⇑χ)
    (f : N →ₗ⁅K,LieAlgebra.Orthogonal.typeD ι K⁆ M) : f = 0 := by
  have hbasis (a : α) : f (bN a) = 0 := by
    let χ : typeDDiagonalCartan K ι → K := typeDWeightEquiv (spinWeight K (idx a))
    have hf : f (bN a) ∈ genWeightSpace M χ :=
      map_genWeightSpace_le (f.restrictLie (typeDDiagonalCartan K ι))
        (LieSubmodule.mem_map_of_mem (hmem a))
    by_contra hne
    obtain ⟨φ, hφ, hφχ⟩ := hM ⟨χ, fun h ↦ hne (by rwa [h, LieSubmodule.mem_bot] at hf)⟩
    rw [DFunLike.coe_injective hφχ] at hφ
    exact typeDWeightEquiv_spinWeight_notMem_typeDVectorWeightLattice (idx a) hφ
  ext x
  exact LinearMap.congr_fun (bN.ext (f₁ := (f : N →ₗ[K] M)) (f₂ := 0) hbasis) x

/-- Over a field of characteristic zero in positive rank, every `𝔰𝔬(2|ι|)`-module homomorphism from
`ExteriorAlgebra K P.W` into a module `M` whose generalized weights all lie in
`typeDVectorWeightLattice K ι` vanishes identically. -/
theorem typeDSpinLieRep_lieModuleHom_eq_zero (hline : P.line = ⊥)
    (hM : ∀ χ : Weight K (typeDDiagonalCartan K ι) M,
      ∃ φ ∈ typeDVectorWeightLattice K ι, ⇑φ = ⇑χ) :
    let _ := LieRingModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    let _ := LieModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    ∀ f : ExteriorAlgebra K P.W →ₗ⁅K,LieAlgebra.Orthogonal.typeD ι K⁆ M, f = 0 := by
  intro _ _ f
  refine lieModuleHom_eq_zero_of_spinWeight_basis b.ExteriorAlgebra id (fun s ↦ ?_) hM f
  rw [← LieSubmodule.mem_toSubmodule, P.genWeightSpace_typeDSpinLieRep_spinWeight b hline]
  exact Submodule.mem_span_singleton_self _

/-- Over a field of characteristic zero in positive rank, every `𝔰𝔬(2|ι|)`-module homomorphism from
`spinPlus Q P` into a module `M` whose generalized weights all lie in
`typeDVectorWeightLattice K ι` vanishes identically. -/
theorem typeDSpinPlusLieRep_lieModuleHom_eq_zero (hline : P.line = ⊥)
    (hM : ∀ χ : Weight K (typeDDiagonalCartan K ι) M,
      ∃ φ ∈ typeDVectorWeightLattice K ι, ⇑φ = ⇑χ) :
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    ∀ f : spinPlus Q P →ₗ⁅K,LieAlgebra.Orthogonal.typeD ι K⁆ M, f = 0 := by
  intro _ _ f
  refine lieModuleHom_eq_zero_of_spinWeight_basis (P.evenExteriorBasis b) Subtype.val
    (fun s ↦ ?_) hM f
  rw [← LieSubmodule.mem_toSubmodule, P.genWeightSpace_typeDSpinPlusLieRep_spinWeight b hline]
  exact Submodule.mem_span_singleton_self _

/-- Over a field of characteristic zero in positive rank, every `𝔰𝔬(2|ι|)`-module homomorphism from
`spinMinus Q P` into a module `M` whose generalized weights all lie in
`typeDVectorWeightLattice K ι` vanishes identically. -/
theorem typeDSpinMinusLieRep_lieModuleHom_eq_zero (hline : P.line = ⊥)
    (hM : ∀ χ : Weight K (typeDDiagonalCartan K ι) M,
      ∃ φ ∈ typeDVectorWeightLattice K ι, ⇑φ = ⇑χ) :
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    ∀ f : spinMinus Q P →ₗ⁅K,LieAlgebra.Orthogonal.typeD ι K⁆ M, f = 0 := by
  intro _ _ f
  refine lieModuleHom_eq_zero_of_spinWeight_basis (P.oddExteriorBasis b) Subtype.val
    (fun s ↦ ?_) hM f
  rw [← LieSubmodule.mem_toSubmodule, P.genWeightSpace_typeDSpinMinusLieRep_spinWeight b hline]
  exact Submodule.mem_span_singleton_self _

/-- Over a field of characteristic zero in positive rank, `ExteriorAlgebra K P.W` is isomorphic to
no `𝔰𝔬(2|ι|)`-module whose generalized weights all lie in `typeDVectorWeightLattice K ι`. -/
theorem isEmpty_lieModuleEquiv_typeDSpinLieRep (hline : P.line = ⊥)
    (hM : ∀ χ : Weight K (typeDDiagonalCartan K ι) M,
      ∃ φ ∈ typeDVectorWeightLattice K ι, ⇑φ = ⇑χ) :
    let _ := LieRingModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    let _ := LieModule.compLieHom (ExteriorAlgebra K P.W) (P.typeDSpinLieRep b hline)
    IsEmpty (ExteriorAlgebra K P.W ≃ₗ⁅K,LieAlgebra.Orthogonal.typeD ι K⁆ M) := by
  intro _ _
  refine ⟨fun e ↦ one_ne_zero (α := ExteriorAlgebra K P.W) (e.injective ?_)⟩
  rw [map_zero]
  exact LieModuleHom.congr_fun
    (P.typeDSpinLieRep_lieModuleHom_eq_zero b hline hM e.toLieModuleHom) 1

/-- Over a field of characteristic zero in positive rank, `spinPlus Q P` is isomorphic to no
`𝔰𝔬(2|ι|)`-module whose generalized weights all lie in `typeDVectorWeightLattice K ι`. -/
theorem isEmpty_lieModuleEquiv_typeDSpinPlusLieRep (hline : P.line = ⊥)
    (hM : ∀ χ : Weight K (typeDDiagonalCartan K ι) M,
      ∃ φ ∈ typeDVectorWeightLattice K ι, ⇑φ = ⇑χ) :
    let _ := LieRingModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus Q P) (P.typeDSpinPlusLieRep b hline)
    IsEmpty (spinPlus Q P ≃ₗ⁅K,LieAlgebra.Orthogonal.typeD ι K⁆ M) := by
  intro _ _
  let s₀ : {s : Finset ι // Even s.card} := ⟨∅, by simp⟩
  refine ⟨fun e ↦ (P.evenExteriorBasis b).ne_zero s₀ (e.injective ?_)⟩
  rw [map_zero]
  exact LieModuleHom.congr_fun
    (P.typeDSpinPlusLieRep_lieModuleHom_eq_zero b hline hM e.toLieModuleHom)
    (P.evenExteriorBasis b s₀)

/-- Over a field of characteristic zero in positive rank, `spinMinus Q P` is isomorphic to no
`𝔰𝔬(2|ι|)`-module whose generalized weights all lie in `typeDVectorWeightLattice K ι`. -/
theorem isEmpty_lieModuleEquiv_typeDSpinMinusLieRep (hline : P.line = ⊥)
    (hM : ∀ χ : Weight K (typeDDiagonalCartan K ι) M,
      ∃ φ ∈ typeDVectorWeightLattice K ι, ⇑φ = ⇑χ) :
    let _ := LieRingModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus Q P) (P.typeDSpinMinusLieRep b hline)
    IsEmpty (spinMinus Q P ≃ₗ⁅K,LieAlgebra.Orthogonal.typeD ι K⁆ M) := by
  intro _ _
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let s₁ : {s : Finset ι // Odd s.card} := ⟨{i₀}, by simp⟩
  refine ⟨fun e ↦ (P.oddExteriorBasis b).ne_zero s₁ (e.injective ?_)⟩
  rw [map_zero]
  exact LieModuleHom.congr_fun
    (P.typeDSpinMinusLieRep_lieModuleHom_eq_zero b hline hM e.toLieModuleHom)
    (P.oddExteriorBasis b s₁)

end VectorDisjointness

end SpinPolarizationData

/-- Concrete rank-two rational non-vacuity witness on `splitEvenPolarization ℚ 2` (`ι = Fin 2`)
against the `4`-dimensional standard Type-`D₂` module `Fin 2 ⊕ Fin 2 → ℚ`. -/
theorem isEmpty_lieModuleEquiv_splitEvenPolarization_two_standard :
    let P := splitEvenPolarization ℚ 2
    let b := splitEvenBasis ℚ 2
    let hline := splitEvenPolarization_line ℚ 2
    let _ := LieRingModule.compLieHom (ExteriorAlgebra ℚ P.W) (P.typeDSpinLieRep b hline)
    let _ := LieModule.compLieHom (ExteriorAlgebra ℚ P.W) (P.typeDSpinLieRep b hline)
    let _ := LieRingModule.compLieHom (spinPlus (splitEvenForm ℚ 2) P)
      (P.typeDSpinPlusLieRep b hline)
    let _ := LieModule.compLieHom (spinPlus (splitEvenForm ℚ 2) P) (P.typeDSpinPlusLieRep b hline)
    let _ := LieRingModule.compLieHom (spinMinus (splitEvenForm ℚ 2) P)
      (P.typeDSpinMinusLieRep b hline)
    let _ := LieModule.compLieHom (spinMinus (splitEvenForm ℚ 2) P) (P.typeDSpinMinusLieRep b hline)
    typeDEpsilon (K := ℚ) (ι := Fin 2) 0 ∈ typeDVectorWeightLattice ℚ (Fin 2) ∧
      typeDWeightEquiv (K := ℚ) (ι := Fin 2) (spinWeight ℚ ∅) ∉
        typeDVectorWeightLattice ℚ (Fin 2) ∧
      IsEmpty (ExteriorAlgebra ℚ P.W ≃ₗ⁅ℚ,LieAlgebra.Orthogonal.typeD (Fin 2) ℚ⁆
        (Fin 2 ⊕ Fin 2 → ℚ)) ∧
      IsEmpty (spinPlus (splitEvenForm ℚ 2) P ≃ₗ⁅ℚ,LieAlgebra.Orthogonal.typeD (Fin 2) ℚ⁆
        (Fin 2 ⊕ Fin 2 → ℚ)) ∧
      IsEmpty (spinMinus (splitEvenForm ℚ 2) P ≃ₗ⁅ℚ,LieAlgebra.Orthogonal.typeD (Fin 2) ℚ⁆
        (Fin 2 ⊕ Fin 2 → ℚ)) := by
  intro P b hline _ _ _ _ _ _
  exact ⟨typeDEpsilon_mem_typeDVectorWeightLattice 0,
    typeDWeightEquiv_spinWeight_notMem_typeDVectorWeightLattice ∅,
    P.isEmpty_lieModuleEquiv_typeDSpinLieRep b hline exists_mem_typeDVectorWeightLattice_standard,
    P.isEmpty_lieModuleEquiv_typeDSpinPlusLieRep b hline
      exists_mem_typeDVectorWeightLattice_standard,
    P.isEmpty_lieModuleEquiv_typeDSpinMinusLieRep b hline
      exists_mem_typeDVectorWeightLattice_standard⟩

end TauCeti
