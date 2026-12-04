module

public import PaperLib.CategoryTheory.DG.QuasiEquivalence
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Cohomologically Proper Differential Graded Categories and Homological Euler Pairings

For a differential graded category `C` over a commutative ring `R` (`TauCeti.DGCategory R C`),
objects `X, Y : C` have Hom complex `dgHomComplex R X Y` and cohomological support
`dgCohomologicalSupport R X Y : Set ℤ` recording the degrees `n : ℤ` where
`(dgHomComplex R X Y).homology n` is nontrivial. `C` is **cohomologically proper** over `R`
(`TauCeti.IsCohomologicallyProper R C`) when every support is finite and every cohomology module is
finitely generated over `R`; over a field `K`, this guards `dgTotalHomRank K X Y : ℕ` and
`dgEulerPairing K X Y : ℤ`.

We characterize cohomological properness over any commutative ring `R` via finite generation of
`⨁ n : ℤ, (dgHomComplex R X Y).homology n`, construct `H⁰(C)` actions on Hom cohomology, prove
invariance under quasi-fully-faithful DG functors, quasi-equivalences, `H⁰`-isomorphisms, and
`Cᵒᵖ`, and build single-object DG algebra witnesses `B K` (proper) and `B K[X]` (non-proper).

## Main declarations

* `TauCeti.dgCohomologicalSupport`, `TauCeti.IsCohomologicallyProper`, and
  `TauCeti.dgCohomologicalSupportFinset`: cohomological support and cohomological properness.
* `TauCeti.dgTotalHomRank` and `TauCeti.dgEulerPairing`: total Hom cohomology rank and homological
  Euler pairing over a field `K`, guarded by `[IsCohomologicallyProper K C]`.
* `TauCeti.finite_dgCohomologicalSupport_and_finite_homology_iff`,
  `TauCeti.isCohomologicallyProper_iff_finite_directSum`, and
  `TauCeti.dgTotalHomRank_eq_finrank_directSum`: total direct-sum cohomology characterizations.
* `TauCeti.dgPrecompCochainMap`, `TauCeti.dgPostcompCochainMap`,
  `TauCeti.DGHomotopyCategory.homCohomologyPrecomp`,
  `TauCeti.DGHomotopyCategory.homCohomologyPostcomp`, and
  `TauCeti.dgHomCohomologyEquivOfHomotopyIso`: `H⁰(C)` actions and isomorphism equivalences.
* `CategoryTheory.EnrichedFunctor.IsQuasiFullyFaithful.isCohomologicallyProper_source`,
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.isCohomologicallyProper_iff`, and
  `TauCeti.isCohomologicallyProper_op_iff`: quasi-equivalence, `H⁰`, and opposite invariance.
* `TauCeti.isDGAlgebra_trivialGrading_zero`, `TauCeti.dgSingleObjTrivialZeroHomologyZeroEquiv`,
  `TauCeti.nontrivial_dgHomComplex_homology_zero_dgSingleObj_field`,
  `TauCeti.instIsCohomologicallyProperDGSingleObjField`, and
  `TauCeti.not_isCohomologicallyProper_dgSingleObj_polynomial`: single-object `B K` vs. `B K[X]`.
-/

public section

open CategoryTheory HomologicalComplex Opposite Polynomial
open scoped DirectSum

universe v u u₁ u₂

namespace TauCeti

/-! ### Cohomological support, properness, and homological Euler pairings -/

section PropernessDefs

variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/-- The **cohomological support** of `(X, Y)` in a differential graded category over `R`: the set of
degrees `n : ℤ` where `(dgHomComplex R X Y).homology n` is nontrivial. -/
def dgCohomologicalSupport (X Y : C) : Set ℤ :=
  {n : ℤ | Nontrivial ((dgHomComplex R X Y).homology n)}

/-- Definitional formula for `TauCeti.dgCohomologicalSupport`. -/
theorem dgCohomologicalSupport_def (X Y : C) :
    dgCohomologicalSupport R X Y =
      {n : ℤ | Nontrivial ((dgHomComplex R X Y).homology n)} := by rfl

/-- A degree `n : ℤ` belongs to `dgCohomologicalSupport R X Y` iff the `n`-th Hom cohomology is
nontrivial. -/
@[simp, grind =]
theorem mem_dgCohomologicalSupport_iff {X Y : C} {n : ℤ} :
    n ∈ dgCohomologicalSupport R X Y ↔ Nontrivial ((dgHomComplex R X Y).homology n) := Iff.rfl

/-- A degree `n : ℤ` lies outside `dgCohomologicalSupport R X Y` if and only if the `n`-th
cohomology of `dgHomComplex R X Y` is a subsingleton. -/
theorem notMem_dgCohomologicalSupport_iff {X Y : C} {n : ℤ} :
    n ∉ dgCohomologicalSupport R X Y ↔ Subsingleton ((dgHomComplex R X Y).homology n) :=
  not_nontrivial_iff_subsingleton

/-- Levelwise additive equivalences on Hom cohomology preserve cohomological supports. -/
theorem dgCohomologicalSupport_eq_of_equiv {R' : Type*} [CommRing R'] {C' : Type*}
    [DGCategory R' C'] {X Y : C} {X' Y' : C'}
    (e : ∀ n : ℤ, ((dgHomComplex R X Y).homology n) ≃+ ((dgHomComplex R' X' Y').homology n)) :
    dgCohomologicalSupport R X Y = dgCohomologicalSupport R' X' Y' := by
  ext n; exact (e n).toEquiv.nontrivial_congr

end PropernessDefs

/-- A differential graded category `C` over `R` is **cohomologically proper** if every pairwise
cohomological support is finite and every Hom cohomology module is finitely generated over `R`. -/
class IsCohomologicallyProper (R : Type v) [CommRing R] (C : Type u) [DGCategory R C] : Prop where
  /-- Every pair of objects has finite cohomological support in `ℤ`. -/
  finite_support : ∀ X Y : C, (dgCohomologicalSupport R X Y).Finite
  /-- Every Hom cohomology module is finitely generated over `R`. -/
  finite_homology : ∀ (X Y : C) (n : ℤ), Module.Finite R ((dgHomComplex R X Y).homology n)

section PropernessAPI

variable (R : Type v) [CommRing R]

/-- Unfolding characterization of `TauCeti.IsCohomologicallyProper`. -/
@[grind =]
theorem isCohomologicallyProper_iff (C : Type u) [DGCategory R C] :
    IsCohomologicallyProper R C ↔
      (∀ X Y : C, (dgCohomologicalSupport R X Y).Finite) ∧
        (∀ (X Y : C) (n : ℤ), Module.Finite R ((dgHomComplex R X Y).homology n)) :=
  ⟨fun h ↦ ⟨h.finite_support, h.finite_homology⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {C : Type u} [DGCategory R C] [IsCohomologicallyProper R C]

/-- In a cohomologically proper DG category, every pairwise cohomological support is finite. -/
theorem finite_dgCohomologicalSupport (X Y : C) : (dgCohomologicalSupport R X Y).Finite :=
  IsCohomologicallyProper.finite_support X Y

/-- The finite cohomological support `Finset ℤ` of `(X, Y)` in a cohomologically proper DG
category. -/
noncomputable def dgCohomologicalSupportFinset (X Y : C) : Finset ℤ :=
  (finite_dgCohomologicalSupport R X Y).toFinset

/-- Definitional formula for `TauCeti.dgCohomologicalSupportFinset`. -/
theorem dgCohomologicalSupportFinset_def (X Y : C) :
    dgCohomologicalSupportFinset R X Y = (finite_dgCohomologicalSupport R X Y).toFinset := by rfl

/-- Membership in `dgCohomologicalSupportFinset R X Y` holds iff `n`-th Hom cohomology is
nontrivial. -/
@[simp, grind =]
theorem mem_dgCohomologicalSupportFinset_iff {X Y : C} {n : ℤ} :
    n ∈ dgCohomologicalSupportFinset R X Y ↔ Nontrivial ((dgHomComplex R X Y).homology n) :=
  (finite_dgCohomologicalSupport R X Y).mem_toFinset

/-- Coercing `dgCohomologicalSupportFinset R X Y` to `Set ℤ` yields `dgCohomologicalSupport`. -/
@[simp]
theorem coe_dgCohomologicalSupportFinset (X Y : C) :
    (dgCohomologicalSupportFinset R X Y : Set ℤ) = dgCohomologicalSupport R X Y :=
  (finite_dgCohomologicalSupport R X Y).coe_toFinset

/-- In a cohomologically proper DG category over `R`, every Hom cohomology group is finitely
generated over `R`. -/
instance instModuleFiniteDGHomComplexHomology (X Y : C) (n : ℤ) :
    Module.Finite R ((dgHomComplex R X Y).homology n) :=
  IsCohomologicallyProper.finite_homology X Y n

end PropernessAPI

section EulerPairing

variable (K : Type v) [Field K] {C : Type u} [DGCategory K C] [IsCohomologicallyProper K C]

/-- The **total Hom cohomology rank** `h_C(X, Y) = ∑_{n ∈ supp(X, Y)} dim_K H^n(Hom_C(X, Y))` of
`(X, Y)` in a cohomologically proper DG category over a field `K`. -/
noncomputable def dgTotalHomRank (X Y : C) : ℕ :=
  ∑ n ∈ dgCohomologicalSupportFinset K X Y, Module.finrank K ((dgHomComplex K X Y).homology n)

/-- Definitional formula for `TauCeti.dgTotalHomRank`. -/
theorem dgTotalHomRank_def (X Y : C) :
    dgTotalHomRank K X Y = ∑ n ∈ dgCohomologicalSupportFinset K X Y,
      Module.finrank K ((dgHomComplex K X Y).homology n) := by rfl

/-- The **homological Euler pairing** of `(X, Y)` in a cohomologically proper DG category over a
field `K`, defined by `χ_C(X, Y) = ∑_{n ∈ supp(X, Y)} (-1)^n dim_K H^n(Hom_C(X, Y))`. -/
noncomputable def dgEulerPairing (X Y : C) : ℤ :=
  ∑ n ∈ dgCohomologicalSupportFinset K X Y,
    (n.negOnePow : ℤ) * (Module.finrank K ((dgHomComplex K X Y).homology n) : ℤ)

/-- Definitional formula for `TauCeti.dgEulerPairing`. -/
theorem dgEulerPairing_def (X Y : C) :
    dgEulerPairing K X Y = ∑ n ∈ dgCohomologicalSupportFinset K X Y,
      (n.negOnePow : ℤ) * (Module.finrank K ((dgHomComplex K X Y).homology n) : ℤ) := by rfl

private lemma finrank_homology_eq_zero_of_notMem {X Y : C} {n : ℤ}
    (hn : n ∉ dgCohomologicalSupportFinset K X Y) :
    Module.finrank K ((dgHomComplex K X Y).homology n) = 0 := by
  rw [mem_dgCohomologicalSupportFinset_iff, not_nontrivial_iff_subsingleton] at hn
  exact Module.finrank_eq_zero_of_subsingleton K _

/-- Summing `dim_K H^n(Hom_C(X, Y))` over any finite set `S : Finset ℤ` containing the
cohomological support yields `dgTotalHomRank K X Y`. -/
theorem dgTotalHomRank_eq_sum_of_subset {X Y : C} {S : Finset ℤ}
    (hS : dgCohomologicalSupport K X Y ⊆ (S : Set ℤ)) :
    (∑ n ∈ S, Module.finrank K ((dgHomComplex K X Y).homology n)) = dgTotalHomRank K X Y := by
  refine (Finset.sum_subset (Finset.coe_subset.mp ?_) fun n _ hn ↦
    finrank_homology_eq_zero_of_notMem K hn).symm
  rwa [coe_dgCohomologicalSupportFinset]

/-- Summing `(-1)^n dim_K H^n(Hom_C(X, Y))` over any `S : Finset ℤ` containing the support yields
`dgEulerPairing K X Y`. -/
theorem dgEulerPairing_eq_sum_of_subset {X Y : C} {S : Finset ℤ}
    (hS : dgCohomologicalSupport K X Y ⊆ (S : Set ℤ)) :
    (∑ n ∈ S, (n.negOnePow : ℤ) *
        (Module.finrank K ((dgHomComplex K X Y).homology n) : ℤ)) = dgEulerPairing K X Y := by
  refine (Finset.sum_subset (Finset.coe_subset.mp ?_) fun n _ hn ↦ ?_).symm
  · rwa [coe_dgCohomologicalSupportFinset]
  · simp [finrank_homology_eq_zero_of_notMem K hn]

end EulerPairing

/-! ### Total cohomology characterization of cohomological properness -/

section TotalCohomology

private noncomputable def directSumSupportLinearEquiv (R : Type*) [Semiring R] {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (S : Set ι) (hS : ∀ i, i ∉ S → Subsingleton (M i)) :
    (⨁ i : ι, M i) ≃ₗ[R] (⨁ i : S, M i.1) := by
  classical
  exact LinearEquiv.ofLinearMap
    (DirectSum.toModule R ι (⨁ i : S, M i.1) fun i ↦
      if hi : i ∈ S then DirectSum.lof R S (fun j : S ↦ M j.1) ⟨i, hi⟩ else 0)
    (DirectSum.toModule R S (⨁ i : ι, M i) fun j ↦ DirectSum.lof R ι M j.1)
    (by apply DirectSum.linearMap_ext R; rintro ⟨i, hi⟩; ext x; simp [hi])
    (by
      apply DirectSum.linearMap_ext R; intro i; ext x
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [Subsingleton.elim (h := hS i hi) x 0])

private lemma finite_support_and_finite_iff_finite_directSum {R : Type*} [Semiring R] {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    ({i : ι | Nontrivial (M i)}.Finite ∧ ∀ i : ι, Module.Finite R (M i)) ↔
      Module.Finite R (⨁ i : ι, M i) := by
  classical
  constructor
  · rintro ⟨hS, hM⟩
    let S : Set ι := {i : ι | Nontrivial (M i)}
    have : Finite S := hS.to_subtype
    have : ∀ j : S, Module.Finite R (M j.1) := fun j ↦ hM j.1
    exact Module.Finite.equiv
      (directSumSupportLinearEquiv R M S fun i hi ↦ not_nontrivial_iff_subsingleton.mp hi).symm
  · intro hfin
    have hcomp : ∀ i : ι, Function.Surjective (DirectSum.component R ι M i) := fun i x ↦
      ⟨DirectSum.lof R ι M i x, DirectSum.component.lof_self R i x⟩
    refine ⟨?_, fun i ↦ Module.Finite.of_surjective (DirectSum.component R ι M i) (hcomp i)⟩
    obtain ⟨G, hG⟩ := hfin.fg_top
    refine ((G.biUnion fun g ↦ g.support).finite_toSet).subset fun i hi ↦ ?_
    rw [Set.mem_ofPred_eq] at hi
    by_contra hnotMem
    have hzero_on_G : ∀ g ∈ (G : Set (⨁ j : ι, M j)),
        DirectSum.component R ι M i g = 0 := by
      intro g hg
      rw [Finset.mem_coe, Finset.mem_biUnion] at hnotMem
      push Not at hnotMem
      have hgi := hnotMem g (Finset.mem_coe.mp hg)
      rw [DFinsupp.mem_support_toFun, not_not] at hgi
      rwa [← DirectSum.apply_eq_component R]
    have hker : (⊤ : Submodule R (⨁ j : ι, M j)) ≤
        LinearMap.ker (DirectSum.component R ι M i) := by
      rw [← hG, Submodule.span_le]; exact hzero_on_G
    obtain ⟨x, y, hxy⟩ := hi
    obtain ⟨gx, rfl⟩ := hcomp i x
    obtain ⟨gy, rfl⟩ := hcomp i y
    exact hxy ((hker Submodule.mem_top).trans (hker Submodule.mem_top).symm)

/-- **Pairwise Total Cohomology Characterization**: for fixed `X, Y : C` over an arbitrary
commutative ring `R`, `dgCohomologicalSupport R X Y` is finite and every Hom cohomology group is
finitely generated iff `⨁ n : ℤ, (dgHomComplex R X Y).homology n` is finitely generated. -/
theorem finite_dgCohomologicalSupport_and_finite_homology_iff (R : Type v) [CommRing R]
    {C : Type u} [DGCategory R C] (X Y : C) :
    ((dgCohomologicalSupport R X Y).Finite ∧
        ∀ n : ℤ, Module.Finite R ((dgHomComplex R X Y).homology n)) ↔
      Module.Finite R (⨁ n : ℤ, ((dgHomComplex R X Y).homology n)) :=
  finite_support_and_finite_iff_finite_directSum fun n : ℤ ↦ (dgHomComplex R X Y).homology n

/-- **Total Cohomology Characterization of Cohomological Properness**: over an arbitrary commutative
ring `R`, `C` is cohomologically proper over `R` if and only if for every `X, Y : C`, the direct sum
`⨁ n : ℤ, (dgHomComplex R X Y).homology n` is a finitely generated `R`-module. -/
theorem isCohomologicallyProper_iff_finite_directSum (R : Type v) [CommRing R]
    (C : Type u) [DGCategory R C] :
    IsCohomologicallyProper R C ↔
      ∀ X Y : C, Module.Finite R (⨁ n : ℤ, ((dgHomComplex R X Y).homology n)) := by
  rw [isCohomologicallyProper_iff]
  constructor
  · exact fun ⟨hS, hM⟩ X Y ↦
      (finite_dgCohomologicalSupport_and_finite_homology_iff R X Y).mp ⟨hS X Y, hM X Y⟩
  · intro h
    refine ⟨fun X Y ↦ ?_, fun X Y ↦ ?_⟩
    · exact ((finite_dgCohomologicalSupport_and_finite_homology_iff R X Y).mpr (h X Y)).1
    · exact ((finite_dgCohomologicalSupport_and_finite_homology_iff R X Y).mpr (h X Y)).2

/-- In a cohomologically proper DG category over `R`, the total Hom cohomology direct sum between
any two objects is a finitely generated `R`-module. -/
instance instModuleFiniteDirectSumDGHomComplexHomology (R : Type v) [CommRing R]
    {C : Type u} [DGCategory R C] [IsCohomologicallyProper R C] (X Y : C) :
    Module.Finite R (⨁ n : ℤ, ((dgHomComplex R X Y).homology n)) :=
  (isCohomologicallyProper_iff_finite_directSum R C).mp ‹_› X Y

/-- Over a field `K`, `dgTotalHomRank K X Y` equals the `K`-dimension of the total Hom cohomology
`⨁ n : ℤ, (dgHomComplex K X Y).homology n`. -/
theorem dgTotalHomRank_eq_finrank_directSum (K : Type v) [Field K] {C : Type u} [DGCategory K C]
    [IsCohomologicallyProper K C] (X Y : C) :
    dgTotalHomRank K X Y = Module.finrank K (⨁ n : ℤ, ((dgHomComplex K X Y).homology n)) := by
  classical
  let S := dgCohomologicalSupportFinset K X Y
  have hEquiv := directSumSupportLinearEquiv K (fun n : ℤ ↦ (dgHomComplex K X Y).homology n)
    (S : Set ℤ) fun n hn ↦ by
      rwa [coe_dgCohomologicalSupportFinset, notMem_dgCohomologicalSupport_iff] at hn
  rw [LinearEquiv.finrank_eq hEquiv, Module.finrank_directSum, dgTotalHomRank_def]
  exact (Finset.sum_attach S fun n ↦ Module.finrank K ((dgHomComplex K X Y).homology n)).symm

end TotalCohomology

/-! ### Homotopy-category action on higher Hom cohomology -/

section HomotopyAction

variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/-- A degree-`-1` homotopy `h` with `d(h) = f - f'` induces a cochain homotopy between the
precomposition cochain maps of `f` and `f'`. -/
noncomputable def dgPrecompHomotopy {X' X : C} {f f' : DGHom R 0 X' X}
    (hf : f ∈ dgCycles R X' X) (hf' : f' ∈ dgCycles R X' X)
    (h : DGHom R (-1) X' X) (hh : dgDifferential R (-1) h = f - f') (Y : C) :
    Homotopy (dgPrecompCochainMap R f hf Y) (dgPrecompCochainMap R f' hf' Y) where
  hom p q :=
    if hpq : q + 1 = p then
      ModuleCat.ofHom
        { toFun u := dgComp R h u (by omega)
          map_add' u v := dgComp_add R h u v _
          map_smul' r u := dgComp_smul R r h u _ }
    else 0
  zero p q hpq := dite_eq_right_iff.mpr fun hrel ↦ (hpq hrel).elim
  comm p := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p by simp),
      dite_eq_left (by omega : p + 1 = p + 1), dite_eq_left (by omega : p - 1 + 1 = p)]
    ext u
    simp only [dgPrecompCochainMap_f_apply, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hleib := dgHomComplex_d_dgComp R (neg_add_cancel 1) (rfl : p + 1 = p + 1)
      (sub_add_cancel p 1) h u (by omega : -1 + p = p - 1)
    rw [show ((dgHomComplex R X' X).d (-1) 0).hom h = dgDifferential R (-1) h from rfl,
      hh, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul] at hleib
    calc dgComp R f u (zero_add p)
        = dgComp R (f - f') u (zero_add p) + dgComp R f' u (zero_add p) := by
          rw [← add_dgComp, sub_add_cancel]
      _ = _ := by
          have heq : dgComp R (f - f') u (zero_add p) =
              ((dgHomComplex R X' Y).d (p - 1) p).hom (dgComp R h u (by omega)) +
                dgComp R h (((dgHomComplex R X Y).d p (p + 1)).hom u) (by omega) := by
            rw [hleib]; abel
          rw [heq]; abel

/-- A degree-`-1` homotopy `k` with `d(k) = g - g'` induces a cochain homotopy (carrying the Koszul
sign `p.negOnePow` in degree `p`) between the postcomposition cochain maps of `g` and `g'`. -/
noncomputable def dgPostcompHomotopy {Y Y' : C} {g g' : DGHom R 0 Y Y'}
    (hg : g ∈ dgCycles R Y Y') (hg' : g' ∈ dgCycles R Y Y')
    (k : DGHom R (-1) Y Y') (hk : dgDifferential R (-1) k = g - g') (X : C) :
    Homotopy (dgPostcompCochainMap R g hg X) (dgPostcompCochainMap R g' hg' X) where
  hom p q :=
    if hpq : q + 1 = p then
      ModuleCat.ofHom
        { toFun u := p.negOnePow • dgComp R u k (by omega)
          map_add' u v := by rw [add_dgComp, smul_add]
          map_smul' r u := by rw [smul_dgComp, RingHom.id_apply, smul_comm] }
    else 0
  zero p q hpq := dite_eq_right_iff.mpr fun hrel ↦ (hpq hrel).elim
  comm p := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p by simp),
      dite_eq_left (by omega : p + 1 = p + 1), dite_eq_left (by omega : p - 1 + 1 = p)]
    ext u
    simp only [dgPostcompCochainMap_f_apply, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hleib := dgHomComplex_d_dgComp R (rfl : p + 1 = p + 1) (neg_add_cancel 1)
      (sub_add_cancel p 1) u k (by omega : p + -1 = p - 1)
    rw [show ((dgHomComplex R Y Y').d (-1) 0).hom k = dgDifferential R (-1) k from rfl,
      hk] at hleib
    have hmap : ((dgHomComplex R X Y').d (p - 1) p).hom (p.negOnePow • dgComp R u k (by omega)) =
        p.negOnePow • ((dgHomComplex R X Y').d (p - 1) p).hom (dgComp R u k (by omega)) :=
      map_zsmul_unit ((dgHomComplex R X Y').d (p - 1) p).hom p.negOnePow _
    rw [hmap, hleib, smul_add, smul_smul, Int.units_mul_self, one_smul,
      Int.negOnePow_succ, Units.neg_smul]
    calc dgComp R u g (add_zero p)
        = dgComp R u (g - g') (add_zero p) + dgComp R u g' (add_zero p) := by
          rw [← dgComp_add, sub_add_cancel]
      _ = _ := by abel

/-- The map induced on `n`-th Hom cohomology by precomposition with `f ∈ dgCycles R X' X` depends
only on the homotopy class `DGHomotopyCategory.homOf R f hf`. -/
theorem homologyMap_dgPrecompCochainMap_eq_of_homOf_eq {X' X : C} {f f' : DGHom R 0 X' X}
    (hf : f ∈ dgCycles R X' X) (hf' : f' ∈ dgCycles R X' X)
    (heq : DGHomotopyCategory.homOf R f hf = DGHomotopyCategory.homOf R f' hf') (Y : C) (n : ℤ) :
    homologyMap (dgPrecompCochainMap R f hf Y) n =
      homologyMap (dgPrecompCochainMap R f' hf' Y) n := by
  rw [DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries] at heq
  obtain ⟨h, hh⟩ := heq
  exact (dgPrecompHomotopy R hf hf' h hh Y).homologyMap_eq n

/-- The map induced on `n`-th Hom cohomology by postcomposition with `g ∈ dgCycles R Y Y'` depends
only on the homotopy class `DGHomotopyCategory.homOf R g hg`. -/
theorem homologyMap_dgPostcompCochainMap_eq_of_homOf_eq {Y Y' : C} {g g' : DGHom R 0 Y Y'}
    (hg : g ∈ dgCycles R Y Y') (hg' : g' ∈ dgCycles R Y Y')
    (heq : DGHomotopyCategory.homOf R g hg = DGHomotopyCategory.homOf R g' hg') (X : C) (n : ℤ) :
    homologyMap (dgPostcompCochainMap R g hg X) n =
      homologyMap (dgPostcompCochainMap R g' hg' X) n := by
  rw [DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries] at heq
  obtain ⟨k, hk⟩ := heq
  exact (dgPostcompHomotopy R hg hg' k hk X).homologyMap_eq n

namespace DGHomotopyCategory

/-- Contravariant precomposition action of a morphism `α : of R X' ⟶ of R X` in `H⁰(C)` on
`((dgHomComplex R _ Y).homology n)` as an `R`-linear map. -/
noncomputable def homCohomologyPrecomp {X' X : C} (α : of R X' ⟶ of R X) (Y : C) (n : ℤ) :
    ((dgHomComplex R X Y).homology n) →ₗ[R] ((dgHomComplex R X' Y).homology n) :=
  let hα := exists_homOf_eq R α
  (homologyMap (dgPrecompCochainMap R hα.choose hα.choose_spec.choose Y) n).hom

/-- On the homotopy class of a degree-`0` cocycle `f`, precomposition acts via the induced
cohomology map of `dgPrecompCochainMap R f hf Y`. -/
@[simp]
theorem homCohomologyPrecomp_homOf {X' X : C} (f : DGHom R 0 X' X) (hf : f ∈ dgCycles R X' X)
    (Y : C) (n : ℤ) :
    homCohomologyPrecomp R (homOf R f hf) Y n =
      (homologyMap (dgPrecompCochainMap R f hf Y) n).hom := by
  let hα := exists_homOf_eq R (homOf R f hf)
  exact congrArg ModuleCat.Hom.hom (homologyMap_dgPrecompCochainMap_eq_of_homOf_eq R
    hα.choose_spec.choose hf hα.choose_spec.choose_spec Y n)

/-- Precomposition with the identity morphism in `H⁰(C)` acts as `LinearMap.id` on cohomology. -/
@[simp]
theorem homCohomologyPrecomp_id (X Y : C) (n : ℤ) :
    homCohomologyPrecomp R (𝟙 (of R X)) Y n = LinearMap.id := by
  rw [← homOf_dgId R X, homCohomologyPrecomp_homOf, dgPrecompCochainMap_dgId, homologyMap_id]; rfl

/-- Precomposition in `H⁰(C)` acts contravariantly on Hom cohomology. -/
@[simp]
theorem homCohomologyPrecomp_comp {X'' X' X : C} (α' : of R X'' ⟶ of R X')
    (α : of R X' ⟶ of R X) (Y : C) (n : ℤ) :
    homCohomologyPrecomp R (α' ≫ α) Y n =
      (homCohomologyPrecomp R α' Y n).comp (homCohomologyPrecomp R α Y n) := by
  obtain ⟨f', hf', rfl⟩ := exists_homOf_eq R α'
  obtain ⟨f, hf, rfl⟩ := exists_homOf_eq R α
  rw [homOf_comp, homCohomologyPrecomp_homOf, homCohomologyPrecomp_homOf,
    homCohomologyPrecomp_homOf, dgPrecompCochainMap_dgCompZero, homologyMap_comp]
  rfl

/-- Covariant postcomposition action of a morphism `β : of R Y ⟶ of R Y'` in `H⁰(C)` on
`((dgHomComplex R X _).homology n)` as an `R`-linear map. -/
noncomputable def homCohomologyPostcomp (X : C) {Y Y' : C} (β : of R Y ⟶ of R Y') (n : ℤ) :
    ((dgHomComplex R X Y).homology n) →ₗ[R] ((dgHomComplex R X Y').homology n) :=
  let hβ := exists_homOf_eq R β
  (homologyMap (dgPostcompCochainMap R hβ.choose hβ.choose_spec.choose X) n).hom

/-- On the homotopy class of a degree-`0` cocycle `g`, postcomposition acts via the induced
cohomology map of `dgPostcompCochainMap R g hg X`. -/
@[simp]
theorem homCohomologyPostcomp_homOf (X : C) {Y Y' : C} (g : DGHom R 0 Y Y')
    (hg : g ∈ dgCycles R Y Y') (n : ℤ) :
    homCohomologyPostcomp R X (homOf R g hg) n =
      (homologyMap (dgPostcompCochainMap R g hg X) n).hom := by
  let hβ := exists_homOf_eq R (homOf R g hg)
  exact congrArg ModuleCat.Hom.hom (homologyMap_dgPostcompCochainMap_eq_of_homOf_eq R
    hβ.choose_spec.choose hg hβ.choose_spec.choose_spec X n)

/-- Postcomposition with the identity morphism in `H⁰(C)` acts as `LinearMap.id` on cohomology. -/
@[simp]
theorem homCohomologyPostcomp_id (X Y : C) (n : ℤ) :
    homCohomologyPostcomp R X (𝟙 (of R Y)) n = LinearMap.id := by
  rw [← homOf_dgId R Y, homCohomologyPostcomp_homOf, dgPostcompCochainMap_dgId, homologyMap_id]
  rfl

/-- Postcomposition in `H⁰(C)` acts covariantly on Hom cohomology. -/
@[simp]
theorem homCohomologyPostcomp_comp (X : C) {Y Y' Y'' : C} (β : of R Y ⟶ of R Y')
    (β' : of R Y' ⟶ of R Y'') (n : ℤ) :
    homCohomologyPostcomp R X (β ≫ β') n =
      (homCohomologyPostcomp R X β' n).comp (homCohomologyPostcomp R X β n) := by
  obtain ⟨g, hg, rfl⟩ := exists_homOf_eq R β
  obtain ⟨g', hg', rfl⟩ := exists_homOf_eq R β'
  rw [homOf_comp, homCohomologyPostcomp_homOf, homCohomologyPostcomp_homOf,
    homCohomologyPostcomp_homOf, dgPostcompCochainMap_dgCompZero, homologyMap_comp]
  rfl

/-- Precomposition and postcomposition actions of `H⁰(C)` on higher Hom cohomology commute. -/
theorem homCohomologyPostcomp_comp_precomp {X' X Y Y' : C} (α : of R X' ⟶ of R X)
    (β : of R Y ⟶ of R Y') (n : ℤ) :
    (homCohomologyPostcomp R X' β n).comp (homCohomologyPrecomp R α Y n) =
      (homCohomologyPrecomp R α Y' n).comp (homCohomologyPostcomp R X β n) := by
  obtain ⟨f, hf, rfl⟩ := exists_homOf_eq R α
  obtain ⟨g, hg, rfl⟩ := exists_homOf_eq R β
  simp only [homCohomologyPrecomp_homOf, homCohomologyPostcomp_homOf]
  rw [← ModuleCat.hom_comp, ← homologyMap_comp, dgPrecompCochainMap_comp_dgPostcompCochainMap,
    homologyMap_comp, ModuleCat.hom_comp]

end DGHomotopyCategory

/-- Any pair of isomorphisms `eX : of R X ≅ of R X'` and `eY : of R Y ≅ of R Y'` in the homotopy
category `H⁰(C)` induces an `R`-linear equivalence on `n`-th Hom cohomology between `(X, Y)` and
`(X', Y')` for every `n : ℤ`. -/
noncomputable def dgHomCohomologyEquivOfHomotopyIso {X X' Y Y' : C}
    (eX : DGHomotopyCategory.of R X ≅ DGHomotopyCategory.of R X')
    (eY : DGHomotopyCategory.of R Y ≅ DGHomotopyCategory.of R Y') (n : ℤ) :
    ((dgHomComplex R X Y).homology n) ≃ₗ[R] ((dgHomComplex R X' Y').homology n) :=
  LinearEquiv.ofLinearMap
    ((DGHomotopyCategory.homCohomologyPostcomp R X' eY.hom n).comp
      (DGHomotopyCategory.homCohomologyPrecomp R eX.inv Y n))
    ((DGHomotopyCategory.homCohomologyPrecomp R eX.hom Y n).comp
      (DGHomotopyCategory.homCohomologyPostcomp R X' eY.inv n))
    (by
      rw [LinearMap.comp_assoc,
        ← LinearMap.comp_assoc _ (DGHomotopyCategory.homCohomologyPrecomp R eX.hom Y n),
        ← DGHomotopyCategory.homCohomologyPrecomp_comp, eX.inv_hom_id,
        DGHomotopyCategory.homCohomologyPrecomp_id, LinearMap.id_comp,
        ← DGHomotopyCategory.homCohomologyPostcomp_comp, eY.inv_hom_id,
        DGHomotopyCategory.homCohomologyPostcomp_id])
    (by
      rw [LinearMap.comp_assoc,
        ← LinearMap.comp_assoc _ (DGHomotopyCategory.homCohomologyPostcomp R X' eY.hom n),
        ← DGHomotopyCategory.homCohomologyPostcomp_comp, eY.hom_inv_id,
        DGHomotopyCategory.homCohomologyPostcomp_id, LinearMap.id_comp,
        ← DGHomotopyCategory.homCohomologyPrecomp_comp, eX.hom_inv_id,
        DGHomotopyCategory.homCohomologyPrecomp_id])

/-- Evaluation formula for `TauCeti.dgHomCohomologyEquivOfHomotopyIso`. -/
@[simp]
theorem dgHomCohomologyEquivOfHomotopyIso_apply {X X' Y Y' : C}
    (eX : DGHomotopyCategory.of R X ≅ DGHomotopyCategory.of R X')
    (eY : DGHomotopyCategory.of R Y ≅ DGHomotopyCategory.of R Y') (n : ℤ)
    (c : (dgHomComplex R X Y).homology n) :
    dgHomCohomologyEquivOfHomotopyIso R eX eY n c =
      DGHomotopyCategory.homCohomologyPostcomp R X' eY.hom n
        (DGHomotopyCategory.homCohomologyPrecomp R eX.inv Y n c) := by rfl

/-- Evaluation formula for the inverse of `TauCeti.dgHomCohomologyEquivOfHomotopyIso`. -/
@[simp]
theorem dgHomCohomologyEquivOfHomotopyIso_symm_apply {X X' Y Y' : C}
    (eX : DGHomotopyCategory.of R X ≅ DGHomotopyCategory.of R X')
    (eY : DGHomotopyCategory.of R Y ≅ DGHomotopyCategory.of R Y') (n : ℤ)
    (c : (dgHomComplex R X' Y').homology n) :
    (dgHomCohomologyEquivOfHomotopyIso R eX eY n).symm c =
      DGHomotopyCategory.homCohomologyPrecomp R eX.hom Y n
        (DGHomotopyCategory.homCohomologyPostcomp R X' eY.inv n c) := by rfl

/-- Identity isomorphisms in `H⁰(C)` induce the identity equivalence on Hom cohomology. -/
@[simp]
theorem dgHomCohomologyEquivOfHomotopyIso_refl (X Y : C) (n : ℤ) :
    dgHomCohomologyEquivOfHomotopyIso R (Iso.refl (DGHomotopyCategory.of R X))
      (Iso.refl (DGHomotopyCategory.of R Y)) n = LinearEquiv.refl R _ := by
  ext c
  simp only [dgHomCohomologyEquivOfHomotopyIso_apply, Iso.refl_hom, Iso.refl_inv,
    DGHomotopyCategory.homCohomologyPrecomp_id, DGHomotopyCategory.homCohomologyPostcomp_id,
    LinearMap.id_coe, LinearEquiv.refl_apply]
  rfl

/-- Isomorphisms `X ≅ X'` and `Y ≅ Y'` in `H⁰(C)` preserve the cohomological support:
`dgCohomologicalSupport R X Y = dgCohomologicalSupport R X' Y'`. -/
theorem dgCohomologicalSupport_eq_of_homotopyIso {X X' Y Y' : C}
    (eX : DGHomotopyCategory.of R X ≅ DGHomotopyCategory.of R X')
    (eY : DGHomotopyCategory.of R Y ≅ DGHomotopyCategory.of R Y') :
    dgCohomologicalSupport R X Y = dgCohomologicalSupport R X' Y' :=
  dgCohomologicalSupport_eq_of_equiv R fun n ↦
    (dgHomCohomologyEquivOfHomotopyIso R eX eY n).toAddEquiv

end HomotopyAction

end TauCeti

/-! ### Quasi-equivalence invariance, opposite invariance, and Euler pairing permanence -/

namespace CategoryTheory.EnrichedFunctor

open TauCeti

section InvarianceRing

variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂} [DGCategory R C] [DGCategory R D]
  {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}

/-- A quasi-fully-faithful DG functor `F : C ⟶ D` induces an `R`-linear equivalence on `n`-th Hom
cohomology in every degree `n : ℤ`. -/
noncomputable def IsQuasiFullyFaithful.homologyLinearEquiv (hF : F.IsQuasiFullyFaithful) (X Y : C)
    (n : ℤ) :
    ((dgHomComplex R X Y).homology n) ≃ₗ[R] ((dgHomComplex R (F.obj X) (F.obj Y)).homology n) :=
  have := hF.isIso_homologyMap X Y n
  (asIso (homologyMap (F.map X Y) n)).toLinearEquiv

/-- A quasi-fully-faithful DG functor preserves cohomological supports:
`dgCohomologicalSupport R X Y = dgCohomologicalSupport R (F.obj X) (F.obj Y)`. -/
theorem IsQuasiFullyFaithful.dgCohomologicalSupport_eq (hF : F.IsQuasiFullyFaithful) (X Y : C) :
    dgCohomologicalSupport R X Y = dgCohomologicalSupport R (F.obj X) (F.obj Y) :=
  dgCohomologicalSupport_eq_of_equiv R fun n ↦ (hF.homologyLinearEquiv X Y n).toAddEquiv

/-- If `F : C ⟶ D` is a quasi-fully-faithful DG functor and `D` is cohomologically proper over
`R`, then `C` is cohomologically proper over `R`. -/
theorem IsQuasiFullyFaithful.isCohomologicallyProper_source (hF : F.IsQuasiFullyFaithful)
    (hD : IsCohomologicallyProper R D) : IsCohomologicallyProper R C where
  finite_support X Y := hF.dgCohomologicalSupport_eq X Y ▸ hD.finite_support (F.obj X) (F.obj Y)
  finite_homology X Y n :=
    have := hD.finite_homology (F.obj X) (F.obj Y) n
    Module.Finite.equiv (hF.homologyLinearEquiv X Y n).symm

/-- **Quasi-Equivalence Invariance of Cohomological Properness**: if `F : C ⟶ D` is a
quasi-equivalence of differential graded categories over `R`, then `C` is cohomologically proper
over `R` if and only if `D` is cohomologically proper over `R`. -/
theorem IsQuasiEquivalence.isCohomologicallyProper_iff (hF : F.IsQuasiEquivalence) :
    IsCohomologicallyProper R C ↔ IsCohomologicallyProper R D := by
  refine ⟨fun hC ↦ ?_, hF.isQuasiFullyFaithful.isCohomologicallyProper_source⟩
  have hPair : ∀ U V : D, ∃ X Y : C, ∀ n : ℤ,
      Nonempty (((dgHomComplex R X Y).homology n) ≃ₗ[R] ((dgHomComplex R U V).homology n)) := by
    intro U V
    obtain ⟨X, ⟨eX⟩⟩ := hF.essentiallySurjective U
    obtain ⟨Y, ⟨eY⟩⟩ := hF.essentiallySurjective V
    exact ⟨X, Y, fun n ↦ ⟨(hF.isQuasiFullyFaithful.homologyLinearEquiv X Y n).trans
      (dgHomCohomologyEquivOfHomotopyIso R eX eY n)⟩⟩
  refine ⟨fun U V ↦ ?_, fun U V n ↦ ?_⟩
  · obtain ⟨X, Y, hEquiv⟩ := hPair U V
    rw [← dgCohomologicalSupport_eq_of_equiv R fun n ↦ (Classical.choice (hEquiv n)).toAddEquiv]
    exact hC.finite_support X Y
  · obtain ⟨X, Y, hEquiv⟩ := hPair U V
    have := hC.finite_homology X Y n
    exact Module.Finite.equiv (Classical.choice (hEquiv n))

end InvarianceRing

section InvarianceField

variable {K : Type v} [Field K] {C : Type u₁} {D : Type u₂} [DGCategory K C] [DGCategory K D]
  [IsCohomologicallyProper K C] [IsCohomologicallyProper K D]
  {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} K) ℤ) C D}

/-- A quasi-fully-faithful DG functor over a field `K` preserves the total Hom cohomology rank:
`dgTotalHomRank K (F.obj X) (F.obj Y) = dgTotalHomRank K X Y`. -/
theorem IsQuasiFullyFaithful.dgTotalHomRank_obj (hF : F.IsQuasiFullyFaithful) (X Y : C) :
    dgTotalHomRank K (F.obj X) (F.obj Y) = dgTotalHomRank K X Y := by
  have hsupp : dgCohomologicalSupportFinset K (F.obj X) (F.obj Y) =
      dgCohomologicalSupportFinset K X Y := by
    rw [← Finset.coe_inj, coe_dgCohomologicalSupportFinset, coe_dgCohomologicalSupportFinset,
      hF.dgCohomologicalSupport_eq X Y]
  rw [dgTotalHomRank_def, dgTotalHomRank_def, hsupp]
  exact Finset.sum_congr rfl fun n _ ↦
    (LinearEquiv.finrank_eq (hF.homologyLinearEquiv X Y n)).symm

/-- A quasi-fully-faithful DG functor over a field `K` preserves the homological Euler pairing:
`dgEulerPairing K (F.obj X) (F.obj Y) = dgEulerPairing K X Y`. -/
theorem IsQuasiFullyFaithful.dgEulerPairing_obj (hF : F.IsQuasiFullyFaithful) (X Y : C) :
    dgEulerPairing K (F.obj X) (F.obj Y) = dgEulerPairing K X Y := by
  have hsupp : dgCohomologicalSupportFinset K (F.obj X) (F.obj Y) =
      dgCohomologicalSupportFinset K X Y := by
    rw [← Finset.coe_inj, coe_dgCohomologicalSupportFinset, coe_dgCohomologicalSupportFinset,
      hF.dgCohomologicalSupport_eq X Y]
  rw [dgEulerPairing_def, dgEulerPairing_def, hsupp]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LinearEquiv.finrank_eq (hF.homologyLinearEquiv X Y n)]

end InvarianceField

end CategoryTheory.EnrichedFunctor

namespace TauCeti

section OppositeAndIsoInvariance

variable (R : Type v) [CommRing R]

/-- In the opposite differential graded category `Cᵒᵖ`, the cohomological support of
`(Opposite.op X, Opposite.op Y)` equals `dgCohomologicalSupport R Y X`. -/
@[simp]
theorem dgCohomologicalSupport_op {C : Type u} [DGCategory R C] (X Y : C) :
    dgCohomologicalSupport R (Opposite.op X) (Opposite.op Y) = dgCohomologicalSupport R Y X := by
  rfl

/-- **Opposite Invariance of Cohomological Properness**: the opposite differential graded category
`Cᵒᵖ` is cohomologically proper over `R` iff `C` is cohomologically proper over `R`. -/
theorem isCohomologicallyProper_op_iff (C : Type u) [DGCategory R C] :
    IsCohomologicallyProper R Cᵒᵖ ↔ IsCohomologicallyProper R C :=
  ⟨fun h ↦ ⟨fun X Y ↦ h.finite_support (op Y) (op X),
    fun X Y n ↦ h.finite_homology (op Y) (op X) n⟩,
  fun h ↦ ⟨fun X Y ↦ h.finite_support Y.unop X.unop,
    fun X Y n ↦ h.finite_homology Y.unop X.unop n⟩⟩

/-- The opposite of a cohomologically proper differential graded category is cohomologically
proper. -/
instance instIsCohomologicallyProperOp {C : Type u} [DGCategory R C] [IsCohomologicallyProper R C] :
    IsCohomologicallyProper R Cᵒᵖ :=
  (isCohomologicallyProper_op_iff R C).mpr ‹_›

end OppositeAndIsoInvariance

section FieldPermanence

variable (K : Type v) [Field K] {C : Type u} [DGCategory K C] [IsCohomologicallyProper K C]

/-- Any pair of isomorphisms `X ≅ X'` and `Y ≅ Y'` in `H⁰(C)` preserves `dgTotalHomRank`:
`dgTotalHomRank K X Y = dgTotalHomRank K X' Y'`. -/
theorem dgTotalHomRank_eq_of_homotopyIso {X X' Y Y' : C}
    (eX : DGHomotopyCategory.of K X ≅ DGHomotopyCategory.of K X')
    (eY : DGHomotopyCategory.of K Y ≅ DGHomotopyCategory.of K Y') :
    dgTotalHomRank K X Y = dgTotalHomRank K X' Y' := by
  have hsupp : dgCohomologicalSupportFinset K X Y = dgCohomologicalSupportFinset K X' Y' := by
    rw [← Finset.coe_inj, coe_dgCohomologicalSupportFinset, coe_dgCohomologicalSupportFinset,
      dgCohomologicalSupport_eq_of_homotopyIso K eX eY]
  rw [dgTotalHomRank_def, dgTotalHomRank_def, hsupp]
  exact Finset.sum_congr rfl fun n _ ↦
    LinearEquiv.finrank_eq (dgHomCohomologyEquivOfHomotopyIso K eX eY n)

/-- Any pair of isomorphisms `X ≅ X'` and `Y ≅ Y'` in `H⁰(C)` preserves `dgEulerPairing`:
`dgEulerPairing K X Y = dgEulerPairing K X' Y'`. -/
theorem dgEulerPairing_eq_of_homotopyIso {X X' Y Y' : C}
    (eX : DGHomotopyCategory.of K X ≅ DGHomotopyCategory.of K X')
    (eY : DGHomotopyCategory.of K Y ≅ DGHomotopyCategory.of K Y') :
    dgEulerPairing K X Y = dgEulerPairing K X' Y' := by
  have hsupp : dgCohomologicalSupportFinset K X Y = dgCohomologicalSupportFinset K X' Y' := by
    rw [← Finset.coe_inj, coe_dgCohomologicalSupportFinset, coe_dgCohomologicalSupportFinset,
      dgCohomologicalSupport_eq_of_homotopyIso K eX eY]
  rw [dgEulerPairing_def, dgEulerPairing_def, hsupp]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LinearEquiv.finrank_eq (dgHomCohomologyEquivOfHomotopyIso K eX eY n)]

/-- In the opposite differential graded category `Cᵒᵖ`, the total Hom cohomology rank swaps
arguments: `dgTotalHomRank K (Opposite.op X) (Opposite.op Y) = dgTotalHomRank K Y X`. -/
@[simp]
theorem dgTotalHomRank_op (X Y : C) :
    dgTotalHomRank K (Opposite.op X) (Opposite.op Y) = dgTotalHomRank K Y X := by
  have hsupp : dgCohomologicalSupportFinset K (Opposite.op X) (Opposite.op Y) =
      dgCohomologicalSupportFinset K Y X := by
    rw [← Finset.coe_inj, coe_dgCohomologicalSupportFinset, coe_dgCohomologicalSupportFinset,
      dgCohomologicalSupport_op]
  rw [dgTotalHomRank_def, dgTotalHomRank_def, hsupp]
  rfl

/-- In the opposite differential graded category `Cᵒᵖ`, the homological Euler pairing swaps
arguments: `dgEulerPairing K (Opposite.op X) (Opposite.op Y) = dgEulerPairing K Y X`. -/
@[simp]
theorem dgEulerPairing_op (X Y : C) :
    dgEulerPairing K (Opposite.op X) (Opposite.op Y) = dgEulerPairing K Y X := by
  have hsupp : dgCohomologicalSupportFinset K (Opposite.op X) (Opposite.op Y) =
      dgCohomologicalSupportFinset K Y X := by
    rw [← Finset.coe_inj, coe_dgCohomologicalSupportFinset, coe_dgCohomologicalSupportFinset,
      dgCohomologicalSupport_op]
  rw [dgEulerPairing_def, dgEulerPairing_def, hsupp]
  rfl

end FieldPermanence

/-! ### Single-object differential graded algebras: proper vs. non-proper witnesses -/

section SingleObjWitnesses

section ArbitraryRing

variable (R A : Type u) [CommRing R] [Ring A] [Algebra R A]

/-- Any `R`-algebra `A` carries a differential graded algebra structure concentrated in degree `0`
(`trivialGrading R A 0 = ⊤`, `n ↦ ⊥` for `n ≠ 0`) with zero differential. -/
theorem isDGAlgebra_trivialGrading_zero :
    IsDGAlgebra (trivialGrading R A) (0 : A →ₗ[R] A) :=
  isDGAlgebra_zero (trivialGrading R A)

private lemma dgHomComplex_d_isDGAlgebra_zero {ℬ : ℤ → Submodule R A} [GradedAlgebra ℬ]
    (p q : ℤ) :
    (dgHomComplex R (DGSingleObj.star (isDGAlgebra_zero ℬ))
      (DGSingleObj.star (isDGAlgebra_zero ℬ))).d p q = 0 := by
  by_cases hpq : p + 1 = q
  · subst hpq; ext x
    apply (DGSingleObj.dgHomEquiv _ _ (p + 1)).injective
    apply Subtype.ext; simp
  · exact (dgHomComplex R _ _).shape p q hpq

/-- For any graded `R`-algebra `ℬ` equipped with the zero differential `isDGAlgebra_zero ℬ`, the
`n`-th cohomology of the unique Hom complex in `DGSingleObj (isDGAlgebra_zero ℬ)` is `R`-linearly
isomorphic to the homogeneous piece `ℬ n`. -/
noncomputable def dgSingleObjZeroHomologyEquiv (ℬ : ℤ → Submodule R A) [GradedAlgebra ℬ]
    (n : ℤ) :
    ((dgHomComplex R (DGSingleObj.star (isDGAlgebra_zero ℬ))
      (DGSingleObj.star (isDGAlgebra_zero ℬ))).homology n) ≃ₗ[R] ℬ n :=
  let s := DGSingleObj.star (isDGAlgebra_zero ℬ)
  let K := dgHomComplex R s s
  let S := K.sc' (n - 1) n (n + 1)
  have hf : S.f = 0 := dgHomComplex_d_isDGAlgebra_zero R A (n - 1) n
  have hg : S.g = 0 := dgHomComplex_d_isDGAlgebra_zero R A n (n + 1)
  (K.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros S hf hg).homologyIso).toLinearEquiv.trans
      (DGSingleObj.dgHomEquiv s s n)

/-- For any `R`-algebra `A` viewed as a degree-zero zero-differential DG algebra, the zeroth Hom
cohomology of its single-object DG category is `R`-linearly isomorphic to `A`. -/
noncomputable def dgSingleObjTrivialZeroHomologyZeroEquiv :
    ((dgHomComplex R (DGSingleObj.star (isDGAlgebra_trivialGrading_zero R A))
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero R A))).homology 0) ≃ₗ[R] A :=
  (dgSingleObjZeroHomologyEquiv R A (trivialGrading R A) 0).trans
    ((LinearEquiv.ofEq _ _ (trivialGrading_zero R A)).trans Submodule.topEquiv)

/-- For any `R`-algebra `A` viewed as a degree-zero zero-differential DG algebra, every nonzero
degree `n ≠ 0` Hom cohomology of its single-object DG category is a subsingleton. -/
theorem subsingleton_dgSingleObjTrivialZero_homology_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((dgHomComplex R (DGSingleObj.star (isDGAlgebra_trivialGrading_zero R A))
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero R A))).homology n) := by
  have hbot : Subsingleton (trivialGrading R A n) := by
    rw [trivialGrading_eq_bot R A hn]; infer_instance
  exact (dgSingleObjZeroHomologyEquiv R A (trivialGrading R A) n).toEquiv.subsingleton

end ArbitraryRing

section OverField

variable (K : Type u) [Field K]

/-- For any field `K`, the degree-`0` Hom cohomology of `(star, star)` in `B K` is nontrivial. -/
theorem nontrivial_dgHomComplex_homology_zero_dgSingleObj_field :
    Nontrivial ((dgHomComplex K (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))).homology 0) :=
  (dgSingleObjTrivialZeroHomologyZeroEquiv K K).toEquiv.nontrivial

/-- Viewing a field `K` as a differential graded `K`-algebra concentrated in degree `0` with zero
differential, the cohomological support of the unique object `star` in `DGSingleObj` is `{0}`. -/
@[simp]
theorem dgCohomologicalSupport_dgSingleObj_field :
    dgCohomologicalSupport K (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K)) = {0} := by
  ext n
  rw [mem_dgCohomologicalSupport_iff, Set.mem_singleton_iff]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · by_contra hne
    exact not_nontrivial_iff_subsingleton.mpr
      (subsingleton_dgSingleObjTrivialZero_homology_of_ne_zero K K hne) hn
  · rintro rfl
    exact nontrivial_dgHomComplex_homology_zero_dgSingleObj_field K

/-- **Positive Properness Witness (`B K`)**: for any field `K`, the single-object differential
graded category of `K` (concentrated in degree `0` with zero differential) is cohomologically proper
over `K`. -/
instance instIsCohomologicallyProperDGSingleObjField :
    IsCohomologicallyProper K (DGSingleObj (isDGAlgebra_trivialGrading_zero K K)) where
  finite_support X Y := by
    rw [Unique.eq_default X, Unique.eq_default Y]
    change (dgCohomologicalSupport K (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))).Finite
    rw [dgCohomologicalSupport_dgSingleObj_field K]
    exact Set.finite_singleton 0
  finite_homology X Y n := by
    rw [Unique.eq_default X, Unique.eq_default Y]
    change Module.Finite K
      ((dgHomComplex K (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))
        (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))).homology n)
    by_cases hn : n = 0
    · subst hn; exact Module.Finite.equiv (dgSingleObjTrivialZeroHomologyZeroEquiv K K).symm
    · have : Subsingleton
        ((dgHomComplex K (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))
          (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))).homology n) :=
        subsingleton_dgSingleObjTrivialZero_homology_of_ne_zero K K hn
      infer_instance

/-- For any field `K`, the total Hom cohomology rank of `(star, star)` in `B K` is `1`. -/
@[simp]
theorem dgTotalHomRank_dgSingleObj_field :
    dgTotalHomRank K (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K)) = 1 := by
  have hsupp : dgCohomologicalSupportFinset K
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K)) = {0} := by
    rw [← Finset.coe_inj, coe_dgCohomologicalSupportFinset,
      dgCohomologicalSupport_dgSingleObj_field, Finset.coe_singleton]
  rw [dgTotalHomRank_def, hsupp, Finset.sum_singleton,
    LinearEquiv.finrank_eq (dgSingleObjTrivialZeroHomologyZeroEquiv K K), Module.finrank_self]

/-- For any field `K`, the homological Euler pairing of `(star, star)` in `B K` is `1`. -/
@[simp]
theorem dgEulerPairing_dgSingleObj_field :
    dgEulerPairing K (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K)) = 1 := by
  have hsupp : dgCohomologicalSupportFinset K
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K))
      (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K)) = {0} := by
    rw [← Finset.coe_inj, coe_dgCohomologicalSupportFinset,
      dgCohomologicalSupport_dgSingleObj_field, Finset.coe_singleton]
  rw [dgEulerPairing_def, hsupp, Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_mul,
    LinearEquiv.finrank_eq (dgSingleObjTrivialZeroHomologyZeroEquiv K K), Module.finrank_self,
    Nat.cast_one]

/-- **Negative Properness Witness (`B K[X]`)**: for any field `K`, the single-object differential
graded category of the polynomial algebra `K[X]` (concentrated in degree `0` with zero differential)
is not cohomologically proper over `K`. -/
theorem not_isCohomologicallyProper_dgSingleObj_polynomial :
    ¬ IsCohomologicallyProper K (DGSingleObj (isDGAlgebra_trivialGrading_zero K K[X])) := by
  intro hproper
  have hfin : Module.Finite K
      ((dgHomComplex K (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K[X]))
        (DGSingleObj.star (isDGAlgebra_trivialGrading_zero K K[X]))).homology 0) :=
    hproper.finite_homology _ _ 0
  exact Polynomial.not_finite
    (Module.Finite.equiv (dgSingleObjTrivialZeroHomologyZeroEquiv K K[X]))

end OverField

end SingleObjWitnesses

end TauCeti
