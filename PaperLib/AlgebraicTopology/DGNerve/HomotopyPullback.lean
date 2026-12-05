module

public import TauCeti.CategoryTheory.DG.HomComplexData
public import TauCeti.CategoryTheory.DG.QuasiEquivalence
public import TauCeti.CategoryTheory.DG.HomotopyCategory
public import PaperLib.CategoryTheory.DG.Cohomology.Basic
public import PaperLib.CategoryTheory.DG.QuasiEquivalence
public import PaperLib.AlgebraicTopology.DGNerve.Limits
public import PaperLib.AlgebraicTopology.DGNerve.QuasiEquivalence

/-!
# Mapping-Cocone Homotopy Pullbacks and Path Objects for Differential Graded Categories

This module constructs differential graded homotopy equivalences, mapping-cocone homotopy
pullbacks, and canonical path differential graded categories over a commutative ring `R`, proving
the differential graded category structure, coordinate projection functors, and quasi-equivalence
of the diagonal embedding into the path differential graded category under standard Lean axioms.

## Main declarations
- `CategoryTheory.EnrichedFunctor.DGHomotopyEquiv`: differential graded homotopy equivalences with
  `refl`, `symm`, `trans`, `map`, `ofEq`, and `toIso`.
- `CategoryTheory.EnrichedFunctor.HomotopyPullbackDGObj`,
  `CategoryTheory.EnrichedFunctor.homotopyPullbackDGData`,
  `CategoryTheory.EnrichedFunctor.instDGCategoryHomotopyPullbackDG`,
  `CategoryTheory.EnrichedFunctor.homotopyPullbackDG`.
- `CategoryTheory.EnrichedFunctor.homotopyPullbackDGFst`,
  `CategoryTheory.EnrichedFunctor.homotopyPullbackDGSnd`.
- `CategoryTheory.EnrichedFunctor.pathDG`, `CategoryTheory.EnrichedFunctor.pathDGDiag`,
  `CategoryTheory.EnrichedFunctor.pathDG_quasiEquiv`.
-/

public section

open CategoryTheory Limits Opposite Simplicial TauCeti

universe v u u₁ u₂ u₃

namespace CategoryTheory.EnrichedFunctor

/-! ### 1. Private transport and homology utilities -/

section TransportHelpers

variable {R : Type v} [CommRing R]

private def dgHomCast {D : Type u} [DGCategory R D] {U U' V V' : D} (hU : U = U') (hV : V = V')
    {n : ℤ} : DGHom R n U V ≃ₗ[R] DGHom R n U' V' :=
  hU ▸ hV ▸ LinearEquiv.refl R _

private lemma dgHomCast_rfl {D : Type u} [DGCategory R D] {U V : D} {n : ℤ} (f : DGHom R n U V) :
    dgHomCast (rfl : U = U) (rfl : V = V) f = f := rfl

private lemma dgHomCast_dgDifferential {D : Type u} [DGCategory R D] {U U' V V' : D} (hU : U = U')
    (hV : V = V') {n : ℤ} (f : DGHom R n U V) :
    dgHomCast hU hV (dgDifferential R n f) = dgDifferential R n (dgHomCast hU hV f) := by
  subst hU hV; rfl

private lemma dgHomCast_d {D : Type u} [DGCategory R D] {U U' V V' : D} (hU : U = U') (hV : V = V')
    {a b : ℤ} (f : DGHom R a U V) :
    dgHomCast hU hV (((dgHomComplex R U V).d a b).hom f) =
      ((dgHomComplex R U' V').d a b).hom (dgHomCast hU hV f) := by
  subst hU hV; rfl

private lemma dgHomCast_dgComp {D : Type u} [DGCategory R D] {U U' V V' W W' : D}
    (hU : U = U') (hV : V = V') (hW : W = W') {p q n : ℤ} (h : p + q = n)
    (f : DGHom R p U V) (g : DGHom R q V W) :
    dgHomCast hU hW (dgComp R f g h) =
      dgComp R (dgHomCast hU hV f) (dgHomCast hV hW g) h := by
  subst hU hV hW; rfl

private lemma dgHomCast_dgId {D : Type u} [DGCategory R D] {U U' : D} (hU : U = U') :
    dgHomCast hU hU (dgId R U) = dgId R U' := by
  subst hU; rfl

private lemma dgHomCast_dgMap_of_eq {C : Type u₁} {D : Type u₂} [DGCategory R C] [DGCategory R D]
    {K₁ K₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D} (h : K₁ = K₂)
    {X Y : C} (n : ℤ) (α : DGHom R n X Y) :
    dgHomCast (congrArg (fun K ↦ K.obj X) h) (congrArg (fun K ↦ K.obj Y) h) (K₁.dgMap n α) =
      K₂.dgMap n α := by
  subst h; rfl

private lemma dgHomCast_symm_apply {D : Type u} [DGCategory R D] {U U' V V' : D}
    (hU : U = U') (hV : V = V') {n : ℤ} (f : DGHom R n U' V') :
    (dgHomCast hU hV).symm f = dgHomCast hU.symm hV.symm f := by
  subst hU hV; rfl

private lemma dgHomCast_trans {D : Type u} [DGCategory R D] {U₁ U₂ U₃ V₁ V₂ V₃ : D}
    (hU₁ : U₁ = U₂) (hU₂ : U₂ = U₃) (hV₁ : V₁ = V₂) (hV₂ : V₂ = V₃) {n : ℤ}
    (f : DGHom R n U₁ V₁) :
    dgHomCast hU₂ hV₂ (dgHomCast hU₁ hV₁ f) = dgHomCast (hU₁.trans hU₂) (hV₁.trans hV₂) f := by
  subst hU₁ hU₂ hV₁ hV₂; rfl

private lemma dgHomComplex_d_eq_castDeg {D : Type u} [DGCategory R D] {U V : D}
    {a b : ℤ} (hab : a + 1 = b) (x : DGHom R a U V) :
    ((dgHomComplex R U V).d a b).hom x = castDeg R hab (dgDifferential R a x) := by
  subst hab
  exact (castDeg_self R rfl _).symm

private lemma sub_dgComp {D : Type u} [DGCategory R D] {X Y Z : D} {p q n : ℤ}
    (f₁ f₂ : DGHom R p X Y) (g : DGHom R q Y Z) (h : p + q = n) :
    dgComp R (f₁ - f₂) g h = dgComp R f₁ g h - dgComp R f₂ g h := by
  rw [sub_eq_add_neg, add_dgComp, ← neg_one_smul R f₂, smul_dgComp, neg_one_smul, ← sub_eq_add_neg]

private lemma dgComp_sub {D : Type u} [DGCategory R D] {X Y Z : D} {p q n : ℤ}
    (f : DGHom R p X Y) (g₁ g₂ : DGHom R q Y Z) (h : p + q = n) :
    dgComp R f (g₁ - g₂) h = dgComp R f g₁ h - dgComp R f g₂ h := by
  rw [sub_eq_add_neg, dgComp_add, ← neg_one_smul R g₂, dgComp_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma zsmul_units_dgComp {D : Type u} [DGCategory R D] {X Y Z : D} {p q n : ℤ}
    (c : ℤˣ) (f : DGHom R p X Y) (g : DGHom R q Y Z) (h : p + q = n) :
    dgComp R (c • f) g h = c • dgComp R f g h := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_dgComp]

private lemma dgComp_zsmul_units {D : Type u} [DGCategory R D] {X Y Z : D} {p q n : ℤ}
    (c : ℤˣ) (f : DGHom R p X Y) (g : DGHom R q Y Z) (h : p + q = n) :
    dgComp R f (c • g) h = c • dgComp R f g h := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul R, dgComp_smul]

private lemma d_neg_one_eq_dgDifferential {D : Type u} [DGCategory R D] {U V : D} {n : ℤ}
    (x : DGHom R (n - 1) U V) :
    ((dgHomComplex R U V).d (n - 1) n).hom x =
      castDeg R (sub_add_cancel n 1) (dgDifferential R (n - 1) x) :=
  dgHomComplex_d_eq_castDeg (sub_add_cancel n 1) x

private lemma d_eq_zero_of_dgDifferential_eq_zero {D : Type u} [DGCategory R D] {U V : D}
    {a b : ℤ} {x : DGHom R a U V} (hx : dgDifferential R a x = 0) :
    ((dgHomComplex R U V).d a b).hom x = 0 := by
  by_cases hab : a + 1 = b
  · rw [dgHomComplex_d_eq_castDeg hab x, hx, map_zero]
  · rw [HomologicalComplex.shape _ a b (by simpa [ComplexShape.up_Rel] using hab)]; rfl

private lemma d_d_apply_zero {D : Type u} [DGCategory R D] {U V : D} {a b c : ℤ}
    (x : DGHom R a U V) :
    ((dgHomComplex R U V).d b c).hom (((dgHomComplex R U V).d a b).hom x) = 0 := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom ((dgHomComplex R U V).d_comp_d a b c)) x
  exact h

private lemma isIso_homologyMap_of_cycles {C : Type u₁} {D : Type u₂} [DGCategory R C]
    [DGCategory R D] (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    {X Y : C} (n : ℤ)
    (hinj : ∀ (f : DGHom R n X Y), dgDifferential R n f = 0 →
      (∃ u : DGHom R (n - 1) (F.obj X) (F.obj Y),
        ((dgHomComplex R (F.obj X) (F.obj Y)).d (n - 1) n).hom u = F.dgMap n f) →
      ∃ v : DGHom R (n - 1) X Y, ((dgHomComplex R X Y).d (n - 1) n).hom v = f)
    (hsurj : ∀ (g : DGHom R n (F.obj X) (F.obj Y)), dgDifferential R n g = 0 →
      ∃ (f : DGHom R n X Y), dgDifferential R n f = 0 ∧
        ∃ u : DGHom R (n - 1) (F.obj X) (F.obj Y),
          ((dgHomComplex R (F.obj X) (F.obj Y)).d (n - 1) n).hom u = F.dgMap n f - g) :
    IsIso (HomologicalComplex.homologyMap (F.map X Y) n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ hc
    obtain ⟨f₁, hf₁, rfl⟩ := exists_dgCohomologyClass_eq R c₁
    obtain ⟨f₂, hf₂, rfl⟩ := exists_dgCohomologyClass_eq R c₂
    rw [dgCohomologyClass_eq_iff, mem_dgBoundariesDeg]
    rw [homologyMap_dgCohomologyClass, homologyMap_dgCohomologyClass,
      dgCohomologyClass_eq_iff, mem_dgBoundariesDeg] at hc
    have hdiff : dgDifferential R n (f₁ - f₂) = 0 := by
      rw [map_sub, (mem_dgCyclesDeg R).mp hf₁, (mem_dgCyclesDeg R).mp hf₂, sub_self]
    refine hinj (f₁ - f₂) hdiff ?_
    obtain ⟨u, hu⟩ := hc
    refine ⟨u, hu.trans ?_⟩
    rw [map_sub, F.dgMap_apply, F.dgMap_apply]
  · intro c
    obtain ⟨g, hg, rfl⟩ := exists_dgCohomologyClass_eq R c
    obtain ⟨f, hf, u, hu⟩ := hsurj g ((mem_dgCyclesDeg R).mp hg)
    refine ⟨dgCohomologyClass R n f ((mem_dgCyclesDeg R).mpr hf), ?_⟩
    rw [homologyMap_dgCohomologyClass, dgCohomologyClass_eq_iff, mem_dgBoundariesDeg]
    exact ⟨u, hu.trans (by rw [F.dgMap_apply])⟩

private lemma dgMap_boundary_of_isQuasiFullyFaithful {C : Type u₁} {D : Type u₂}
    [DGCategory R C] [DGCategory R D]
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (hF : F.IsQuasiFullyFaithful) {X Y : C} {n : ℤ} {f : DGHom R n X Y}
    (hf : dgDifferential R n f = 0)
    (hb : ∃ u : DGHom R (n - 1) (F.obj X) (F.obj Y),
      ((dgHomComplex R (F.obj X) (F.obj Y)).d (n - 1) n).hom u = F.dgMap n f) :
    ∃ v : DGHom R (n - 1) X Y, ((dgHomComplex R X Y).d (n - 1) n).hom v = f := by
  have hIso := hF.isIso_homologyMap X Y n
  have hinj := ((ConcreteCategory.isIso_iff_bijective _).mp hIso).1
  have hzero : (HomologicalComplex.homologyMap (F.map X Y) n).hom
      (dgCohomologyClass R n f ((mem_dgCyclesDeg R).mpr hf)) = 0 := by
    rw [homologyMap_dgCohomologyClass, dgCohomologyClass_eq_zero_iff, mem_dgBoundariesDeg]
    simpa [F.dgMap_apply] using hb
  have hcl : dgCohomologyClass R n f ((mem_dgCyclesDeg R).mpr hf) = 0 :=
    hinj (hzero.trans (map_zero _).symm)
  exact (mem_dgBoundariesDeg R).mp ((dgCohomologyClass_eq_zero_iff R _).mp hcl)

private lemma exists_cycle_dgMap_sub_boundary_of_isQuasiFullyFaithful {C : Type u₁} {D : Type u₂}
    [DGCategory R C] [DGCategory R D]
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (hF : F.IsQuasiFullyFaithful) {X Y : C} {n : ℤ} {g : DGHom R n (F.obj X) (F.obj Y)}
    (hg : dgDifferential R n g = 0) :
    ∃ (f : DGHom R n X Y), dgDifferential R n f = 0 ∧
      ∃ u : DGHom R (n - 1) (F.obj X) (F.obj Y),
        ((dgHomComplex R (F.obj X) (F.obj Y)).d (n - 1) n).hom u = g - F.dgMap n f := by
  have hIso := hF.isIso_homologyMap X Y n
  have hsurj := ((ConcreteCategory.isIso_iff_bijective _).mp hIso).2
  obtain ⟨c, hc⟩ := hsurj (dgCohomologyClass R n g ((mem_dgCyclesDeg R).mpr hg))
  obtain ⟨f, hf, rfl⟩ := exists_dgCohomologyClass_eq R c
  rw [homologyMap_dgCohomologyClass] at hc
  have hbd := (dgCohomologyClass_eq_iff R _ _).mp hc.symm
  obtain ⟨u, hu⟩ := (mem_dgBoundariesDeg R).mp hbd
  exact ⟨f, (mem_dgCyclesDeg R).mp hf, u, hu.trans (by rw [F.dgMap_apply])⟩

end TransportHelpers

/-! ### 2. Differential graded homotopy equivalences -/

section DGHomotopyEquivSection

/-- A **differential graded homotopy equivalence** between objects `U` and `V` of an `R`-linear
differential graded category `D`: closed degree-`0` morphisms `hom : U → V` and `inv : V → U`
together with degree-`(-1)` chain homotopies `homotopyLeft` and `homotopyRight` witnessing
`d(homotopyLeft) = hom ≫ inv - id_U` and `d(homotopyRight) = inv ≫ hom - id_V`. -/
@[ext]
structure DGHomotopyEquiv (R : Type v) [CommRing R] {D : Type u} [DGCategory R D]
    (U V : D) : Type v where
  /-- Forward closed degree-`0` morphism `U → V`. -/
  hom : DGHom R 0 U V
  /-- Backward closed degree-`0` morphism `V → U`. -/
  inv : DGHom R 0 V U
  /-- Degree-`(-1)` homotopy witnessing `hom ≫ inv ~ id_U`. -/
  homotopyLeft : DGHom R (-1) U U
  /-- Degree-`(-1)` homotopy witnessing `inv ≫ hom ~ id_V`. -/
  homotopyRight : DGHom R (-1) V V
  /-- `hom` is a `0`-cocycle. -/
  hom_closed : dgDifferential R 0 hom = 0
  /-- `inv` is a `0`-cocycle. -/
  inv_closed : dgDifferential R 0 inv = 0
  /-- Boundary equation for `homotopyLeft`. -/
  d_homotopyLeft :
    dgDifferential R (-1) homotopyLeft = dgComp R hom inv (zero_add 0) - dgId R U
  /-- Boundary equation for `homotopyRight`. -/
  d_homotopyRight :
    dgDifferential R (-1) homotopyRight = dgComp R inv hom (zero_add 0) - dgId R V

namespace DGHomotopyEquiv

/-- Reflexivity: the identity differential graded homotopy equivalence on `U`. -/
@[expose] noncomputable def refl (R : Type v) [CommRing R] {D : Type u} [DGCategory R D] (U : D) :
    DGHomotopyEquiv R U U where
  hom := dgId R U
  inv := dgId R U
  homotopyLeft := 0
  homotopyRight := 0
  hom_closed := dgDifferential_dgId R U
  inv_closed := dgDifferential_dgId R U
  d_homotopyLeft := by rw [map_zero, dgId_dgComp, sub_self]
  d_homotopyRight := by rw [map_zero, dgId_dgComp, sub_self]

section Ops

variable {R : Type v} [CommRing R] {D : Type u} [DGCategory R D]

/-- The forward morphism of a `DGHomotopyEquiv` belongs to `dgCycles`. -/
lemma hom_mem_dgCycles {U V : D} (e : DGHomotopyEquiv R U V) : e.hom ∈ dgCycles R U V :=
  (mem_dgCycles R).mpr e.hom_closed

/-- The backward morphism of a `DGHomotopyEquiv` belongs to `dgCycles`. -/
lemma inv_mem_dgCycles {U V : D} (e : DGHomotopyEquiv R U V) : e.inv ∈ dgCycles R V U :=
  (mem_dgCycles R).mpr e.inv_closed

/-- Forward morphism of `DGHomotopyEquiv.refl`. -/
@[simp, grind =] theorem refl_hom (U : D) : (refl R U).hom = dgId R U := rfl

/-- Backward morphism of `DGHomotopyEquiv.refl`. -/
@[simp, grind =] theorem refl_inv (U : D) : (refl R U).inv = dgId R U := rfl

/-- Left homotopy of `DGHomotopyEquiv.refl`. -/
@[simp, grind =] theorem refl_homotopyLeft (U : D) : (refl R U).homotopyLeft = 0 := rfl

/-- Right homotopy of `DGHomotopyEquiv.refl`. -/
@[simp, grind =] theorem refl_homotopyRight (U : D) : (refl R U).homotopyRight = 0 := rfl

/-- Symmetry of differential graded homotopy equivalences. -/
@[expose] noncomputable def symm {U V : D} (e : DGHomotopyEquiv R U V) : DGHomotopyEquiv R V U where
  hom := e.inv
  inv := e.hom
  homotopyLeft := e.homotopyRight
  homotopyRight := e.homotopyLeft
  hom_closed := e.inv_closed
  inv_closed := e.hom_closed
  d_homotopyLeft := e.d_homotopyRight
  d_homotopyRight := e.d_homotopyLeft

/-- Forward morphism of `DGHomotopyEquiv.symm`. -/
@[simp, grind =] theorem symm_hom {U V : D} (e : DGHomotopyEquiv R U V) :
    e.symm.hom = e.inv := rfl

/-- Backward morphism of `DGHomotopyEquiv.symm`. -/
@[simp, grind =] theorem symm_inv {U V : D} (e : DGHomotopyEquiv R U V) :
    e.symm.inv = e.hom := rfl

/-- Left homotopy of `DGHomotopyEquiv.symm`. -/
@[simp, grind =] theorem symm_homotopyLeft {U V : D} (e : DGHomotopyEquiv R U V) :
    e.symm.homotopyLeft = e.homotopyRight := rfl

/-- Right homotopy of `DGHomotopyEquiv.symm`. -/
@[simp, grind =] theorem symm_homotopyRight {U V : D} (e : DGHomotopyEquiv R U V) :
    e.symm.homotopyRight = e.homotopyLeft := rfl

/-- `DGHomotopyEquiv.symm` is an involution. -/
@[simp, grind =] theorem symm_symm {U V : D} (e : DGHomotopyEquiv R U V) :
    e.symm.symm = e := rfl

/-- Transitivity (composition) of differential graded homotopy equivalences. -/
@[expose] noncomputable def trans {U V W : D} (e₁ : DGHomotopyEquiv R U V)
    (e₂ : DGHomotopyEquiv R V W) : DGHomotopyEquiv R U W where
  hom := dgComp R e₁.hom e₂.hom (zero_add 0)
  inv := dgComp R e₂.inv e₁.inv (zero_add 0)
  homotopyLeft :=
    dgComp R e₁.hom (dgComp R e₂.homotopyLeft e₁.inv (add_zero (-1))) (zero_add (-1)) +
      e₁.homotopyLeft
  homotopyRight :=
    dgComp R e₂.inv (dgComp R e₁.homotopyRight e₂.hom (add_zero (-1))) (zero_add (-1)) +
      e₂.homotopyRight
  hom_closed := by
    rw [dgDifferential_dgComp, e₁.hom_closed, e₂.hom_closed, zero_dgComp, dgComp_zero, smul_zero,
      add_zero]
  inv_closed := by
    rw [dgDifferential_dgComp, e₂.inv_closed, e₁.inv_closed, zero_dgComp, dgComp_zero, smul_zero,
      add_zero]
  d_homotopyLeft := by
    rw [map_add, dgDifferential_dgComp, e₁.hom_closed, zero_dgComp, zero_add, Int.negOnePow_zero,
      one_smul, dgDifferential_dgComp, e₂.d_homotopyLeft, e₁.inv_closed, dgComp_zero, smul_zero,
      add_zero, sub_dgComp, dgId_dgComp, dgComp_sub, e₁.d_homotopyLeft, sub_add_sub_cancel]
    congr 1
    rw [← dgComp_assoc R e₁.hom (dgComp R e₂.hom e₂.inv (zero_add 0)) e₁.inv
        (zero_add 0) (zero_add 0) (zero_add 0),
      ← dgComp_assoc R e₁.hom e₂.hom e₂.inv (zero_add 0) (zero_add 0) (zero_add 0),
      dgComp_assoc R (dgComp R e₁.hom e₂.hom (zero_add 0)) e₂.inv e₁.inv
        (zero_add 0) (zero_add 0) (zero_add 0)]
  d_homotopyRight := by
    rw [map_add, dgDifferential_dgComp, e₂.inv_closed, zero_dgComp, zero_add, Int.negOnePow_zero,
      one_smul, dgDifferential_dgComp, e₁.d_homotopyRight, e₂.hom_closed, dgComp_zero, smul_zero,
      add_zero, sub_dgComp, dgId_dgComp, dgComp_sub, e₂.d_homotopyRight, sub_add_sub_cancel]
    congr 1
    rw [← dgComp_assoc R e₂.inv (dgComp R e₁.inv e₁.hom (zero_add 0)) e₂.hom
        (zero_add 0) (zero_add 0) (zero_add 0),
      ← dgComp_assoc R e₂.inv e₁.inv e₁.hom (zero_add 0) (zero_add 0) (zero_add 0),
      dgComp_assoc R (dgComp R e₂.inv e₁.inv (zero_add 0)) e₁.hom e₂.hom
        (zero_add 0) (zero_add 0) (zero_add 0)]

/-- Forward morphism of `DGHomotopyEquiv.trans`. -/
@[simp, grind =] theorem trans_hom {U V W : D} (e₁ : DGHomotopyEquiv R U V)
    (e₂ : DGHomotopyEquiv R V W) :
    (e₁.trans e₂).hom = dgComp R e₁.hom e₂.hom (zero_add 0) := rfl

/-- Backward morphism of `DGHomotopyEquiv.trans`. -/
@[simp, grind =] theorem trans_inv {U V W : D} (e₁ : DGHomotopyEquiv R U V)
    (e₂ : DGHomotopyEquiv R V W) :
    (e₁.trans e₂).inv = dgComp R e₂.inv e₁.inv (zero_add 0) := rfl

/-- Preservation of differential graded homotopy equivalences under any differential graded
functor. -/
@[expose] noncomputable def map {C : Type u₁} {E : Type u₂} [DGCategory R C] [DGCategory R E]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C E) {U V : C}
    (e : DGHomotopyEquiv R U V) : DGHomotopyEquiv R (F.obj U) (F.obj V) where
  hom := F.dgMap 0 e.hom
  inv := F.dgMap 0 e.inv
  homotopyLeft := F.dgMap (-1) e.homotopyLeft
  homotopyRight := F.dgMap (-1) e.homotopyRight
  hom_closed := by rw [← F.dgMap_dgDifferential, e.hom_closed, map_zero]
  inv_closed := by rw [← F.dgMap_dgDifferential, e.inv_closed, map_zero]
  d_homotopyLeft := by
    rw [← F.dgMap_dgDifferential, e.d_homotopyLeft, map_sub, F.dgMap_dgComp]
    exact congrArg (dgComp R (F.dgMap 0 e.hom) (F.dgMap 0 e.inv) (zero_add 0) - ·)
      (F.dgMap_dgId U)
  d_homotopyRight := by
    rw [← F.dgMap_dgDifferential, e.d_homotopyRight, map_sub, F.dgMap_dgComp]
    exact congrArg (dgComp R (F.dgMap 0 e.inv) (F.dgMap 0 e.hom) (zero_add 0) - ·)
      (F.dgMap_dgId V)

/-- Forward morphism of `DGHomotopyEquiv.map`. -/
@[simp, grind =] theorem map_hom {C : Type u₁} {E : Type u₂} [DGCategory R C] [DGCategory R E]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C E) {U V : C}
    (e : DGHomotopyEquiv R U V) : (e.map F).hom = F.dgMap 0 e.hom := rfl

/-- Backward morphism of `DGHomotopyEquiv.map`. -/
@[simp, grind =] theorem map_inv {C : Type u₁} {E : Type u₂} [DGCategory R C] [DGCategory R E]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C E) {U V : C}
    (e : DGHomotopyEquiv R U V) : (e.map F).inv = F.dgMap 0 e.inv := rfl

/-- Left homotopy of `DGHomotopyEquiv.map`. -/
@[simp, grind =] theorem map_homotopyLeft {C : Type u₁} {E : Type u₂} [DGCategory R C]
    [DGCategory R E] (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C E) {U V : C}
    (e : DGHomotopyEquiv R U V) : (e.map F).homotopyLeft = F.dgMap (-1) e.homotopyLeft := rfl

/-- Right homotopy of `DGHomotopyEquiv.map`. -/
@[simp, grind =] theorem map_homotopyRight {C : Type u₁} {E : Type u₂} [DGCategory R C]
    [DGCategory R E] (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C E) {U V : C}
    (e : DGHomotopyEquiv R U V) : (e.map F).homotopyRight = F.dgMap (-1) e.homotopyRight := rfl

end Ops

/-- A differential graded homotopy equivalence induced by an equality of objects. -/
@[expose] noncomputable def ofEq (R : Type v) [CommRing R] {D : Type u} [DGCategory R D] {U V : D}
    (h : U = V) : DGHomotopyEquiv R U V :=
  h ▸ refl R U

section Ops2

variable {R : Type v} [CommRing R] {D : Type u} [DGCategory R D]

/-- `ofEq` on `rfl` is `refl`. -/
@[simp, grind =] theorem ofEq_rfl (U : D) : ofEq R (rfl : U = U) = refl R U := rfl

/-- Transport a `DGHomotopyEquiv` along endpoint object equalities. -/
@[expose] noncomputable def cast {U U' V V' : D} (hU : U = U') (hV : V = V')
    (e : DGHomotopyEquiv R U V) : DGHomotopyEquiv R U' V' :=
  hU ▸ hV ▸ e

/-- Definitional equation for `DGHomotopyEquiv.cast`. -/
theorem cast_def {U U' V V' : D} (hU : U = U') (hV : V = V') (e : DGHomotopyEquiv R U V) :
    e.cast hU hV = hU ▸ hV ▸ e := rfl

/-- Transport along reflexive endpoint equalities is the identity. -/
@[simp, grind =] theorem cast_rfl {U V : D} (e : DGHomotopyEquiv R U V) :
    e.cast (rfl : U = U) (rfl : V = V) = e := rfl

/-- Forward morphism of `DGHomotopyEquiv.cast`. -/
theorem cast_hom {U U' V V' : D} (hU : U = U') (hV : V = V') (e : DGHomotopyEquiv R U V) :
    (e.cast hU hV).hom = hU ▸ hV ▸ e.hom := by
  subst hU hV; rfl

/-- The isomorphism in the homotopy category `H⁰(D)` induced by a `DGHomotopyEquiv`. -/
@[expose] noncomputable def toIso {U V : D} (e : DGHomotopyEquiv R U V) :
    DGHomotopyCategory.of R U ≅ DGHomotopyCategory.of R V where
  hom := DGHomotopyCategory.homOf R e.hom e.hom_mem_dgCycles
  inv := DGHomotopyCategory.homOf R e.inv e.inv_mem_dgCycles
  hom_inv_id := by
    rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
      DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]
    exact ⟨e.homotopyLeft, e.d_homotopyLeft.trans (by rw [dgCompZero_def])⟩
  inv_hom_id := by
    rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
      DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]
    exact ⟨e.homotopyRight, e.d_homotopyRight.trans (by rw [dgCompZero_def])⟩

/-- Forward morphism of `DGHomotopyEquiv.toIso`. -/
@[simp, grind =] theorem toIso_hom {U V : D} (e : DGHomotopyEquiv R U V) :
    e.toIso.hom = DGHomotopyCategory.homOf R e.hom e.hom_mem_dgCycles := rfl

/-- Inverse morphism of `DGHomotopyEquiv.toIso`. -/
@[simp, grind =] theorem toIso_inv {U V : D} (e : DGHomotopyEquiv R U V) :
    e.toIso.inv = DGHomotopyCategory.homOf R e.inv e.inv_mem_dgCycles := rfl

/-- Any closed degree-`0` morphism whose homotopy class is an isomorphism extends to a
`DGHomotopyEquiv`. -/
theorem exists_of_isIso_homOf {U V : D} (f : DGHom R 0 U V) (hf : f ∈ dgCycles R U V)
    (hIso : IsIso (DGHomotopyCategory.homOf R f hf)) :
    ∃ e : DGHomotopyEquiv R U V, e.hom = f := by
  obtain ⟨g, hg, u, v, hu, hv⟩ := exists_homotopy_inv_of_isIso_homOf R f hf hIso
  refine ⟨{
    hom := f
    inv := g
    homotopyLeft := u
    homotopyRight := v
    hom_closed := (mem_dgCycles R).mp hf
    inv_closed := (mem_dgCycles R).mp hg
    d_homotopyLeft := hu.trans (by rw [dgCompZero_def])
    d_homotopyRight := hv.trans (by rw [dgCompZero_def])
  }, rfl⟩

/-- Any isomorphism in `H⁰(D)` is realized by a `DGHomotopyEquiv`. -/
theorem exists_of_iso {U V : D} (e : DGHomotopyCategory.of R U ≅ DGHomotopyCategory.of R V) :
    ∃ e' : DGHomotopyEquiv R U V, e'.toIso = e := by
  obtain ⟨f, hf, hfe⟩ := DGHomotopyCategory.exists_homOf_eq R e.hom
  have hIso : IsIso (DGHomotopyCategory.homOf R f hf) := hfe.symm ▸ inferInstance
  obtain ⟨e', he'⟩ := exists_of_isIso_homOf f hf hIso
  refine ⟨e', Iso.ext ?_⟩
  simpa [he'] using hfe

end Ops2

end DGHomotopyEquiv

end DGHomotopyEquivSection

/-! ### 3. Mapping-cocone homotopy pullback and path differential graded category -/

section HomotopyPullbackConstruction

variable {R : Type v} [CommRing R]

/-- Objects of the mapping-cocone homotopy pullback of a cospan `F₁ : C₁ → D ← C₂ : F₂` of
differential graded functors: triples `(fst, snd, equiv)` where `equiv` is a differential graded
homotopy equivalence between `F₁.obj fst` and `F₂.obj snd` in `D`. -/
@[ext]
structure HomotopyPullbackDGObj {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D) :
    Type (max u₁ u₂ v) where
  /-- Component in `C₁`. -/
  fst : C₁
  /-- Component in `C₂`. -/
  snd : C₂
  /-- Differential graded homotopy equivalence `F₁.obj fst ≃ F₂.obj snd` in `D`. -/
  equiv : DGHomotopyEquiv R (F₁.obj fst) (F₂.obj snd)

section HomComplex

variable {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
  [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
  (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
  (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)

/-- Degree-`n` morphism module of the mapping-cocone homotopy pullback from `X` to `Y`. -/
abbrev HomotopyPullbackDGHom (n : ℤ) (X Y : HomotopyPullbackDGObj F₁ F₂) : Type v :=
  DGHom R n X.fst Y.fst × DGHom R n X.snd Y.snd × DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)

/-- Differential of the mapping-cocone homotopy pullback hom-complex. -/
@[expose] noncomputable def homotopyPullbackDiff (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ) :
    HomotopyPullbackDGHom F₁ F₂ n X Y →ₗ[R] HomotopyPullbackDGHom F₁ F₂ (n + 1) X Y where
  toFun u :=
    (dgDifferential R n u.1,
     dgDifferential R n u.2.1,
     dgComp R (F₁.dgMap n u.1) Y.equiv.hom (by omega : n + 0 = (n + 1) - 1) -
       dgComp R X.equiv.hom (F₂.dgMap n u.2.1) (by omega : 0 + n = (n + 1) - 1) -
       ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (n - 1) ((n + 1) - 1)).hom u.2.2)
  map_add' u v := by
    ext
    · exact map_add _ _ _
    · exact map_add _ _ _
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_dgComp, dgComp_add]
      abel
  map_smul' r u := by
    ext
    · exact map_smul _ _ _
    · exact map_smul _ _ _
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_dgComp, dgComp_smul,
        RingHom.id_apply, smul_sub]

/-- The differential of the mapping-cocone homotopy pullback hom-complex squares to zero. -/
theorem homotopyPullbackDiff_comp_diff (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ)
    (u : HomotopyPullbackDGHom F₁ F₂ n X Y) :
    homotopyPullbackDiff F₁ F₂ X Y (n + 1) (homotopyPullbackDiff F₁ F₂ X Y n u) = 0 := by
  ext
  · exact dgDifferential_dgDifferential R u.1
  · exact dgDifferential_dgDifferential R u.2.1
  · change dgComp R (F₁.dgMap (n + 1) (dgDifferential R n u.1)) Y.equiv.hom (by omega) -
        dgComp R X.equiv.hom (F₂.dgMap (n + 1) (dgDifferential R n u.2.1)) (by omega) -
        ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (n + 1 - 1) (n + 1 + 1 - 1)).hom
          (dgComp R (F₁.dgMap n u.1) Y.equiv.hom (by omega) -
           dgComp R X.equiv.hom (F₂.dgMap n u.2.1) (by omega) -
           ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (n - 1) (n + 1 - 1)).hom u.2.2) = 0
    rw [map_sub, map_sub, d_d_apply_zero, sub_zero,
      dgHomComplex_d_dgComp R (p' := n + 1) (q' := 1) (n' := n + 1 + 1 - 1)
        rfl rfl (by omega),
      dgHomComplex_d_dgComp R (p' := 1) (q' := n + 1) (n' := n + 1 + 1 - 1)
        rfl rfl (by omega)]
    have hY : ((dgHomComplex R (F₁.obj Y.fst) (F₂.obj Y.snd)).d 0 1).hom Y.equiv.hom = 0 :=
      Y.equiv.hom_closed
    have hX : ((dgHomComplex R (F₁.obj X.fst) (F₂.obj X.snd)).d 0 1).hom X.equiv.hom = 0 :=
      X.equiv.hom_closed
    have hF₁ : ((dgHomComplex R (F₁.obj X.fst) (F₁.obj Y.fst)).d n (n + 1)).hom (F₁.dgMap n u.1) =
        F₁.dgMap (n + 1) (dgDifferential R n u.1) := (F₁.dgMap_dgDifferential u.1).symm
    have hF₂ : ((dgHomComplex R (F₂.obj X.snd) (F₂.obj Y.snd)).d n (n + 1)).hom (F₂.dgMap n u.2.1) =
        F₂.dgMap (n + 1) (dgDifferential R n u.2.1) := (F₂.dgMap_dgDifferential u.2.1).symm
    simp only [hY, hX, hF₁, hF₂, dgComp_zero, zero_dgComp, smul_zero, add_zero, zero_add,
      Int.negOnePow_zero, one_smul, sub_self]

/-- Hom cochain complex of the mapping-cocone homotopy pullback. -/
@[expose] noncomputable def homotopyPullbackHomComplex (X Y : HomotopyPullbackDGObj F₁ F₂) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (HomotopyPullbackDGHom F₁ F₂ n X Y)
  d i j :=
    if h : i + 1 = j then
      ModuleCat.ofHom (homotopyPullbackDiff F₁ F₂ X Y i) ≫
        eqToHom (congrArg (fun k ↦ ModuleCat.of R (HomotopyPullbackDGHom F₁ F₂ k X Y)) h)
    else 0
  shape i j hij := dite_eq_right_iff.mpr fun h ↦ False.elim (hij h)
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    subst hij; subst hjk
    simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
    exact ModuleCat.hom_ext (LinearMap.ext fun u ↦
      homotopyPullbackDiff_comp_diff F₁ F₂ X Y i u)

/-- The `(n, n + 1)` differential of `homotopyPullbackHomComplex` is `homotopyPullbackDiff`. -/
@[simp] theorem homotopyPullbackHomComplex_d_succ (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ) :
    (homotopyPullbackHomComplex F₁ F₂ X Y).d n (n + 1) =
      ModuleCat.ofHom (homotopyPullbackDiff F₁ F₂ X Y n) := by
  change (if h : n + 1 = n + 1 then
    ModuleCat.ofHom (homotopyPullbackDiff F₁ F₂ X Y n) ≫
      eqToHom (congrArg (fun k ↦ ModuleCat.of R (HomotopyPullbackDGHom F₁ F₂ k X Y)) h)
    else 0) = _
  simp

/-- Bilinear composition of the mapping-cocone homotopy pullback. -/
@[expose] noncomputable def homotopyPullbackComp {X Y Z : HomotopyPullbackDGObj F₁ F₂} (p q n : ℤ)
    (h : p + q = n) :
    HomotopyPullbackDGHom F₁ F₂ p X Y →ₗ[R]
      HomotopyPullbackDGHom F₁ F₂ q Y Z →ₗ[R]
        HomotopyPullbackDGHom F₁ F₂ n X Z :=
  LinearMap.mk₂ R
    (fun u v ↦
      (dgComp R u.1 v.1 h,
       dgComp R u.2.1 v.2.1 h,
       p.negOnePow • dgComp R (F₁.dgMap p u.1) v.2.2 (by omega : p + (q - 1) = n - 1) +
         dgComp R u.2.2 (F₂.dgMap q v.2.1) (by omega : (p - 1) + q = n - 1)))
    (fun u₁ u₂ v ↦ by
      ext
      · exact add_dgComp R u₁.1 u₂.1 v.1 h
      · exact add_dgComp R u₁.2.1 u₂.2.1 v.2.1 h
      · simp only [Prod.fst_add, Prod.snd_add, map_add, add_dgComp, smul_add]; abel)
    (fun r u v ↦ by
      ext
      · exact smul_dgComp R r u.1 v.1 h
      · exact smul_dgComp R r u.2.1 v.2.1 h
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_dgComp, smul_add]
        rw [smul_comm p.negOnePow r])
    (fun u v₁ v₂ ↦ by
      ext
      · exact dgComp_add R u.1 v₁.1 v₂.1 h
      · exact dgComp_add R u.2.1 v₁.2.1 v₂.2.1 h
      · simp only [Prod.fst_add, Prod.snd_add, map_add, dgComp_add, smul_add]; abel)
    (fun r u v ↦ by
      ext
      · exact dgComp_smul R r u.1 v.1 h
      · exact dgComp_smul R r u.2.1 v.2.1 h
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, dgComp_smul, smul_add]
        rw [smul_comm p.negOnePow r])

/-- Graded Leibniz rule for the mapping-cocone homotopy pullback composition. -/
theorem homotopyPullback_d_comp {X Y Z : HomotopyPullbackDGObj F₁ F₂} {p q n : ℤ}
    (h : p + q = n) (u : HomotopyPullbackDGHom F₁ F₂ p X Y)
    (v : HomotopyPullbackDGHom F₁ F₂ q Y Z) :
    homotopyPullbackDiff F₁ F₂ X Z n (homotopyPullbackComp F₁ F₂ p q n h u v) =
      homotopyPullbackComp F₁ F₂ (p + 1) q (n + 1) (by omega)
        (homotopyPullbackDiff F₁ F₂ X Y p u) v +
      p.negOnePow • homotopyPullbackComp F₁ F₂ p (q + 1) (n + 1) (by omega)
        u (homotopyPullbackDiff F₁ F₂ Y Z q v) := by
  ext
  · exact dgDifferential_dgComp R u.1 v.1 h
  · exact dgDifferential_dgComp R u.2.1 v.2.1 h
  · change dgComp R (F₁.dgMap n (dgComp R u.1 v.1 h)) Z.equiv.hom (by omega) -
        dgComp R X.equiv.hom (F₂.dgMap n (dgComp R u.2.1 v.2.1 h)) (by omega) -
        ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Z.snd)).d (n - 1) (n + 1 - 1)).hom
          (p.negOnePow • dgComp R (F₁.dgMap p u.1) v.2.2 (by omega) +
           dgComp R u.2.2 (F₂.dgMap q v.2.1) (by omega)) =
      ((p + 1).negOnePow • dgComp R (F₁.dgMap (p + 1) (dgDifferential R p u.1)) v.2.2 (by omega) +
        dgComp R (dgComp R (F₁.dgMap p u.1) Y.equiv.hom (by omega) -
          dgComp R X.equiv.hom (F₂.dgMap p u.2.1) (by omega) -
          ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (p - 1) (p + 1 - 1)).hom u.2.2)
          (F₂.dgMap q v.2.1) (by omega)) +
      p.negOnePow •
        (p.negOnePow • dgComp R (F₁.dgMap p u.1)
          (dgComp R (F₁.dgMap q v.1) Z.equiv.hom (by omega) -
           dgComp R Y.equiv.hom (F₂.dgMap q v.2.1) (by omega) -
           ((dgHomComplex R (F₁.obj Y.fst) (F₂.obj Z.snd)).d (q - 1) (q + 1 - 1)).hom v.2.2)
          (by omega) +
         dgComp R u.2.2 (F₂.dgMap (q + 1) (dgDifferential R q v.2.1)) (by omega))
    rw [F₁.dgMap_dgComp, F₂.dgMap_dgComp, map_add, map_zsmul_unit,
      dgHomComplex_d_dgComp R (p' := p + 1) (q' := q + 1 - 1) (n' := n + 1 - 1)
        rfl (by omega) (by omega),
      dgHomComplex_d_dgComp R (p' := p + 1 - 1) (q' := q + 1) (n' := n + 1 - 1)
        (by omega) rfl (by omega)]
    have hF₁ : ((dgHomComplex R (F₁.obj X.fst) (F₁.obj Y.fst)).d p (p + 1)).hom (F₁.dgMap p u.1) =
        F₁.dgMap (p + 1) (dgDifferential R p u.1) := (F₁.dgMap_dgDifferential u.1).symm
    have hF₂ : ((dgHomComplex R (F₂.obj Y.snd) (F₂.obj Z.snd)).d q (q + 1)).hom (F₂.dgMap q v.2.1) =
        F₂.dgMap (q + 1) (dgDifferential R q v.2.1) := (F₂.dgMap_dgDifferential v.2.1).symm
    rw [hF₁, hF₂]
    have h1 : dgComp R (dgComp R (F₁.dgMap p u.1) (F₁.dgMap q v.1) h) Z.equiv.hom
          (by omega : n + 0 = n + 1 - 1) =
        dgComp R (F₁.dgMap p u.1)
          (dgComp R (F₁.dgMap q v.1) Z.equiv.hom (by omega : q + 0 = q + 1 - 1))
          (by omega : p + (q + 1 - 1) = n + 1 - 1) :=
      dgComp_assoc R (F₁.dgMap p u.1) (F₁.dgMap q v.1) Z.equiv.hom h
        (by omega : q + 0 = q + 1 - 1) (by omega : p + q + 0 = n + 1 - 1)
    have h2 : dgComp R X.equiv.hom (dgComp R (F₂.dgMap p u.2.1) (F₂.dgMap q v.2.1) h)
          (by omega : 0 + n = n + 1 - 1) =
        dgComp R (dgComp R X.equiv.hom (F₂.dgMap p u.2.1) (by omega : 0 + p = p + 1 - 1))
          (F₂.dgMap q v.2.1) (by omega : (p + 1 - 1) + q = n + 1 - 1) :=
      (dgComp_assoc R X.equiv.hom (F₂.dgMap p u.2.1) (F₂.dgMap q v.2.1)
        (by omega : 0 + p = p + 1 - 1) h (by omega : 0 + p + q = n + 1 - 1)).symm
    have h3 : dgComp R (dgComp R (F₁.dgMap p u.1) Y.equiv.hom (by omega : p + 0 = p + 1 - 1))
          (F₂.dgMap q v.2.1) (by omega : (p + 1 - 1) + q = n + 1 - 1) =
        dgComp R (F₁.dgMap p u.1)
          (dgComp R Y.equiv.hom (F₂.dgMap q v.2.1) (by omega : 0 + q = q + 1 - 1))
          (by omega : p + (q + 1 - 1) = n + 1 - 1) :=
      dgComp_assoc R (F₁.dgMap p u.1) Y.equiv.hom (F₂.dgMap q v.2.1)
        (by omega : p + 0 = p + 1 - 1) (by omega : 0 + q = q + 1 - 1)
        (by omega : p + 0 + q = n + 1 - 1)
    have hsign1 : p.negOnePow * p.negOnePow = 1 := by
      rw [← Int.negOnePow_add]; exact Int.negOnePow_even _ ⟨p, rfl⟩
    have hsign2 : (p + 1).negOnePow = -p.negOnePow := by
      rw [Int.negOnePow_succ]
    have hsign3 : (p - 1).negOnePow = -p.negOnePow := by
      have hp : p.negOnePow = -(p - 1).negOnePow := by
        rw [← Int.negOnePow_succ, sub_add_cancel]
      rw [hp, neg_neg]
    have hneg_smul : ∀ (c : ℤˣ) (x : DGHom R (n + 1 - 1) (F₁.obj X.fst) (F₂.obj Z.snd)),
        (-c) • x = -(c • x) := fun c x ↦ by simp [Units.smul_def]
    simp only [sub_dgComp, dgComp_sub, smul_add, smul_sub, ← mul_smul, hsign1, hsign2, hsign3,
      hneg_smul, one_smul, h1, h2, h3]
    abel

/-- Explicit `DGCategoryData` for the mapping-cocone homotopy pullback of `(F₁, F₂)`. -/
@[expose] noncomputable def homotopyPullbackDGData :
    DGCategoryData R (HomotopyPullbackDGObj F₁ F₂) where
  hom X Y := homotopyPullbackHomComplex F₁ F₂ X Y
  comp p q n h := homotopyPullbackComp F₁ F₂ p q n h
  id X := (dgId R X.fst, dgId R X.snd, 0)
  d_comp h u v := by
    simp only [homotopyPullbackHomComplex_d_succ]
    exact homotopyPullback_d_comp F₁ F₂ h u v
  comp_assoc {W X Y Z p q r pq qr n} hpq hqr h u v w := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact dgComp_assoc R u.1 v.1 w.1 hpq hqr h
    · exact dgComp_assoc R u.2.1 v.2.1 w.2.1 hpq hqr h
    · change pq.negOnePow • dgComp R (F₁.dgMap pq (dgComp R u.1 v.1 hpq)) w.2.2 (by omega) +
          dgComp R (p.negOnePow • dgComp R (F₁.dgMap p u.1) v.2.2 (by omega) +
            dgComp R u.2.2 (F₂.dgMap q v.2.1) (by omega)) (F₂.dgMap r w.2.1) (by omega) =
        p.negOnePow • dgComp R (F₁.dgMap p u.1)
          (q.negOnePow • dgComp R (F₁.dgMap q v.1) w.2.2 (by omega) +
           dgComp R v.2.2 (F₂.dgMap r w.2.1) (by omega)) (by omega) +
          dgComp R u.2.2 (F₂.dgMap qr (dgComp R v.2.1 w.2.1 hqr)) (by omega)
      rw [F₁.dgMap_dgComp, F₂.dgMap_dgComp, add_dgComp, dgComp_add, zsmul_units_dgComp,
        dgComp_zsmul_units, smul_add, ← mul_smul, ← Int.negOnePow_add, hpq,
        dgComp_assoc R (F₁.dgMap p u.1) (F₁.dgMap q v.1) w.2.2 hpq
          (by omega : q + (r - 1) = qr - 1) (by omega : p + q + (r - 1) = n - 1),
        dgComp_assoc R (F₁.dgMap p u.1) v.2.2 (F₂.dgMap r w.2.1)
          (by omega : p + (q - 1) = pq - 1) (by omega : (q - 1) + r = qr - 1)
          (by omega : p + (q - 1) + r = n - 1),
        dgComp_assoc R u.2.2 (F₂.dgMap q v.2.1) (F₂.dgMap r w.2.1)
          (by omega : (p - 1) + q = pq - 1) hqr (by omega : (p - 1) + q + r = n - 1)]
      abel
  id_comp {X Y q} v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact dgId_dgComp R v.1
    · exact dgId_dgComp R v.2.1
    · change (0 : ℤ).negOnePow • dgComp R (F₁.dgMap 0 (dgId R X.fst)) v.2.2 (by omega) +
          dgComp R (0 : DGHom R (-1) (F₁.obj X.fst) (F₂.obj X.snd)) (F₂.dgMap q v.2.1) (by omega) =
        v.2.2
      rw [F₁.dgMap_dgId, zero_dgComp, add_zero, Int.negOnePow_zero, one_smul,
        dgId_dgComp R (q := q - 1) v.2.2]
  comp_id {X Y p} u := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact dgComp_dgId R u.1
    · exact dgComp_dgId R u.2.1
    · change p.negOnePow •
          dgComp R (F₁.dgMap p u.1) (0 : DGHom R (-1) (F₁.obj Y.fst) (F₂.obj Y.snd)) (by omega) +
          dgComp R u.2.2 (F₂.dgMap 0 (dgId R Y.snd)) (by omega) = u.2.2
      rw [dgComp_zero, smul_zero, zero_add, F₂.dgMap_dgId, dgComp_dgId R (p := p - 1) u.2.2]

/-- Differential graded category instance on `HomotopyPullbackDGObj F₁ F₂`. -/
noncomputable instance instDGCategoryHomotopyPullbackDG :
    DGCategory R (HomotopyPullbackDGObj F₁ F₂) :=
  (homotopyPullbackDGData F₁ F₂).toDGCategory

/-- The mapping-cocone homotopy pullback as an object of `DGCat R`. -/
@[expose] noncomputable def homotopyPullbackDG : DGCat.{v, max u₁ u₂ v} R :=
  EnrichedCat.of (CochainComplex (ModuleCat.{v} R) ℤ) (HomotopyPullbackDGObj F₁ F₂)

/-- Differential formula in the mapping-cocone homotopy pullback. -/
theorem homotopyPullback_dgDifferential {X Y : HomotopyPullbackDGObj F₁ F₂} (n : ℤ)
    (u : DGHom R n X Y) :
    dgDifferential R n u = homotopyPullbackDiff F₁ F₂ X Y n u := by
  rw [(homotopyPullbackDGData F₁ F₂).dgDifferential_toDGCategory n u]
  exact congrArg (fun f ↦ f.hom u) (homotopyPullbackHomComplex_d_succ F₁ F₂ X Y n)

/-- Composition formula in the mapping-cocone homotopy pullback. -/
theorem homotopyPullback_dgComp {X Y Z : HomotopyPullbackDGObj F₁ F₂} {p q n : ℤ}
    (u : DGHom R p X Y) (v : DGHom R q Y Z) (h : p + q = n) :
    dgComp R u v h = homotopyPullbackComp F₁ F₂ p q n h u v :=
  (homotopyPullbackDGData F₁ F₂).dgComp_toDGCategory u v h

/-- Identity morphism in the mapping-cocone homotopy pullback. -/
theorem homotopyPullback_dgId (X : HomotopyPullbackDGObj F₁ F₂) :
    dgId R X = (dgId R X.fst, dgId R X.snd, 0) :=
  (homotopyPullbackDGData F₁ F₂).dgId_toDGCategory X

/-- Degree `(n - 1) → n` differential formula in the mapping-cocone homotopy pullback. -/
theorem homotopyPullback_d_sub_one {X Y : HomotopyPullbackDGObj F₁ F₂} {n : ℤ}
    (u : DGHom R (n - 1) X Y) :
    ((dgHomComplex R X Y).d (n - 1) n).hom u =
      (((dgHomComplex R X.fst Y.fst).d (n - 1) n).hom u.1,
       ((dgHomComplex R X.snd Y.snd).d (n - 1) n).hom u.2.1,
       dgComp R (F₁.dgMap (n - 1) u.1) Y.equiv.hom (by omega : (n - 1) + 0 = n - 1) -
         dgComp R X.equiv.hom (F₂.dgMap (n - 1) u.2.1) (by omega : 0 + (n - 1) = n - 1) -
         ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (n - 1 - 1) (n - 1)).hom u.2.2) := by
  have haux : ∀ {a b : ℤ} (hab : a + 1 = b) (v : DGHom R a X Y),
      ((dgHomComplex R X Y).d a b).hom v =
        (((dgHomComplex R X.fst Y.fst).d a b).hom v.1,
         ((dgHomComplex R X.snd Y.snd).d a b).hom v.2.1,
         dgComp R (F₁.dgMap a v.1) Y.equiv.hom (by omega : a + 0 = b - 1) -
           dgComp R X.equiv.hom (F₂.dgMap a v.2.1) (by omega : 0 + a = b - 1) -
           ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (a - 1) (b - 1)).hom v.2.2) := by
    intro a b hab v
    subst hab
    exact homotopyPullback_dgDifferential F₁ F₂ a v
  exact haux (sub_add_cancel n 1) u

/-- First coordinate projection `homotopyPullbackDG F₁ F₂ → C₁`. -/
@[expose] noncomputable def homotopyPullbackDGFst :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) (HomotopyPullbackDGObj F₁ F₂) C₁ :=
  EnrichedFunctor.ofDGMap
    (fun X ↦ X.fst)
    (fun {_ _} n ↦ LinearMap.fst R _ _)
    (fun {_ _} n u ↦ by rw [homotopyPullback_dgDifferential]; rfl)
    (fun X ↦ by rw [homotopyPullback_dgId]; rfl)
    (fun {_ _ _ _ _ _} u v h ↦ by rw [homotopyPullback_dgComp]; rfl)

/-- Object action of `homotopyPullbackDGFst`. -/
@[simp, grind =] theorem homotopyPullbackDGFst_obj (X : HomotopyPullbackDGObj F₁ F₂) :
    (homotopyPullbackDGFst F₁ F₂).obj X = X.fst :=
  EnrichedFunctor.ofDGMap_obj _ _ _ _ _ X

/-- Morphism action of `homotopyPullbackDGFst`. -/
@[simp, grind =] theorem homotopyPullbackDGFst_dgMap {X Y : HomotopyPullbackDGObj F₁ F₂}
    (n : ℤ) (u : DGHom R n X Y) :
    (homotopyPullbackDGFst F₁ F₂).dgMap n u = u.1 :=
  EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ n u

/-- Second coordinate projection `homotopyPullbackDG F₁ F₂ → C₂`. -/
@[expose] noncomputable def homotopyPullbackDGSnd :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) (HomotopyPullbackDGObj F₁ F₂) C₂ :=
  EnrichedFunctor.ofDGMap
    (fun X ↦ X.snd)
    (fun {_ _} n ↦ (LinearMap.fst R _ _).comp (LinearMap.snd R _ _))
    (fun {_ _} n u ↦ by rw [homotopyPullback_dgDifferential]; rfl)
    (fun X ↦ by rw [homotopyPullback_dgId]; rfl)
    (fun {_ _ _ _ _ _} u v h ↦ by rw [homotopyPullback_dgComp]; rfl)

/-- Object action of `homotopyPullbackDGSnd`. -/
@[simp, grind =] theorem homotopyPullbackDGSnd_obj (X : HomotopyPullbackDGObj F₁ F₂) :
    (homotopyPullbackDGSnd F₁ F₂).obj X = X.snd :=
  EnrichedFunctor.ofDGMap_obj _ _ _ _ _ X

/-- Morphism action of `homotopyPullbackDGSnd`. -/
@[simp, grind =] theorem homotopyPullbackDGSnd_dgMap {X Y : HomotopyPullbackDGObj F₁ F₂}
    (n : ℤ) (u : DGHom R n X Y) :
    (homotopyPullbackDGSnd F₁ F₂).dgMap n u = u.2.1 :=
  EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ n u

/-- Right-inverse construction in `H⁰(HomotopyPullbackDGObj F₁ F₂)` for any closed degree-`0`
morphism whose two coordinate projections are isomorphisms in `H⁰(C₁)` and `H⁰(C₂)`. -/
private lemma exists_right_inv_in_homotopyPullback {X Y : HomotopyPullbackDGObj F₁ F₂}
    (φ : DGHom R 0 X Y) (hφ : φ ∈ dgCycles R X Y)
    (h1 : IsIso (DGHomotopyCategory.homOf R φ.1
      ((mem_dgCycles R).mpr (by
        have h := congrArg _root_.Prod.fst ((mem_dgCycles R).mp hφ)
        rw [homotopyPullback_dgDifferential] at h; exact h))))
    (h2 : IsIso (DGHomotopyCategory.homOf R φ.2.1
      ((mem_dgCycles R).mpr (by
        have h := congrArg (fun p ↦ p.2.1) ((mem_dgCycles R).mp hφ)
        rw [homotopyPullback_dgDifferential] at h; exact h)))) :
    ∃ (ψ : DGHom R 0 Y X) (hψ : ψ ∈ dgCycles R Y X),
      DGHomotopyCategory.homOf R φ hφ ≫ DGHomotopyCategory.homOf R ψ hψ =
        𝟙 (DGHomotopyCategory.of R X) ∧
      IsIso (DGHomotopyCategory.homOf R ψ.1
        ((mem_dgCycles R).mpr (by
          have h := congrArg _root_.Prod.fst ((mem_dgCycles R).mp hψ)
          rw [homotopyPullback_dgDifferential] at h; exact h))) ∧
      IsIso (DGHomotopyCategory.homOf R ψ.2.1
        ((mem_dgCycles R).mpr (by
          have h := congrArg (fun p ↦ p.2.1) ((mem_dgCycles R).mp hψ)
          rw [homotopyPullback_dgDifferential] at h; exact h))) := by
  let α : DGHom R 0 X.fst Y.fst := φ.1
  let β : DGHom R 0 X.snd Y.snd := φ.2.1
  let η : DGHom R (-1) (F₁.obj X.fst) (F₂.obj Y.snd) := φ.2.2
  have hφd := (mem_dgCycles R).mp hφ
  rw [homotopyPullback_dgDifferential] at hφd
  have hαd : dgDifferential R 0 α = 0 := congrArg _root_.Prod.fst hφd
  have hβd : dgDifferential R 0 β = 0 := congrArg (fun p ↦ p.2.1) hφd
  have hηd : dgComp R (F₁.dgMap 0 α) Y.equiv.hom (zero_add 0) -
      dgComp R X.equiv.hom (F₂.dgMap 0 β) (zero_add 0) -
      ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (-1) 0).hom η = 0 :=
    congrArg (fun p ↦ p.2.2) hφd
  obtain ⟨e₁, he₁⟩ := DGHomotopyEquiv.exists_of_isIso_homOf α ((mem_dgCycles R).mpr hαd) h1
  obtain ⟨e₂, he₂⟩ := DGHomotopyEquiv.exists_of_isIso_homOf β ((mem_dgCycles R).mpr hβd) h2
  have hcommH0 : DGHomotopyCategory.homOf R (F₁.dgMap 0 e₁.hom)
        (F₁.dgMap_mem_dgCycles e₁.hom_mem_dgCycles) ≫
      DGHomotopyCategory.homOf R Y.equiv.hom Y.equiv.hom_mem_dgCycles =
      DGHomotopyCategory.homOf R X.equiv.hom X.equiv.hom_mem_dgCycles ≫
      DGHomotopyCategory.homOf R (F₂.dgMap 0 e₂.hom)
        (F₂.dgMap_mem_dgCycles e₂.hom_mem_dgCycles) := by
    rw [DGHomotopyCategory.homOf_comp, DGHomotopyCategory.homOf_comp,
      DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]
    refine ⟨η, ?_⟩
    rw [dgCompZero_def, dgCompZero_def, he₁, he₂]
    exact (sub_eq_zero.mp hηd).symm
  have hinvH0 : DGHomotopyCategory.homOf R (F₁.dgMap 0 e₁.inv)
        (F₁.dgMap_mem_dgCycles e₁.inv_mem_dgCycles) ≫
      DGHomotopyCategory.homOf R X.equiv.hom X.equiv.hom_mem_dgCycles =
      DGHomotopyCategory.homOf R Y.equiv.hom Y.equiv.hom_mem_dgCycles ≫
      DGHomotopyCategory.homOf R (F₂.dgMap 0 e₂.inv)
        (F₂.dgMap_mem_dgCycles e₂.inv_mem_dgCycles) := by
    have hF1iso : (e₁.map F₁).toIso.hom =
        DGHomotopyCategory.homOf R (F₁.dgMap 0 e₁.hom)
          (F₁.dgMap_mem_dgCycles e₁.hom_mem_dgCycles) := rfl
    have hF1inv : (e₁.map F₁).toIso.inv =
        DGHomotopyCategory.homOf R (F₁.dgMap 0 e₁.inv)
          (F₁.dgMap_mem_dgCycles e₁.inv_mem_dgCycles) := rfl
    have hF2iso : (e₂.map F₂).toIso.hom =
        DGHomotopyCategory.homOf R (F₂.dgMap 0 e₂.hom)
          (F₂.dgMap_mem_dgCycles e₂.hom_mem_dgCycles) := rfl
    have hF2inv : (e₂.map F₂).toIso.inv =
        DGHomotopyCategory.homOf R (F₂.dgMap 0 e₂.inv)
          (F₂.dgMap_mem_dgCycles e₂.inv_mem_dgCycles) := rfl
    rw [← hF1inv, ← hF2inv]
    calc (e₁.map F₁).toIso.inv ≫ DGHomotopyCategory.homOf R X.equiv.hom X.equiv.hom_mem_dgCycles
        = (e₁.map F₁).toIso.inv ≫
            (DGHomotopyCategory.homOf R X.equiv.hom X.equiv.hom_mem_dgCycles ≫
              (e₂.map F₂).toIso.hom) ≫ (e₂.map F₂).toIso.inv := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (e₁.map F₁).toIso.inv ≫
            ((e₁.map F₁).toIso.hom ≫
              DGHomotopyCategory.homOf R Y.equiv.hom Y.equiv.hom_mem_dgCycles) ≫
            (e₂.map F₂).toIso.inv := by rw [← hF1iso, ← hF2iso] at hcommH0; rw [← hcommH0]
      _ = DGHomotopyCategory.homOf R Y.equiv.hom Y.equiv.hom_mem_dgCycles ≫
            (e₂.map F₂).toIso.inv := by
            rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [DGHomotopyCategory.homOf_comp, DGHomotopyCategory.homOf_comp,
    DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries] at hinvH0
  obtain ⟨η₀, hη₀⟩ := hinvH0
  rw [dgCompZero_def, dgCompZero_def] at hη₀
  let z : DGHom R (-1) (F₁.obj X.fst) (F₂.obj X.snd) :=
    (dgComp R (F₁.dgMap 0 α) η₀ (zero_add (-1)) +
      dgComp R η (F₂.dgMap 0 e₂.inv) (add_zero (-1))) -
    (dgComp R (F₁.dgMap (-1) e₁.homotopyLeft) X.equiv.hom (add_zero (-1)) -
      dgComp R X.equiv.hom (F₂.dgMap (-1) e₂.homotopyLeft) (zero_add (-1)))
  have hzd : dgDifferential R (-1) z = 0 := by
    have hF1id : F₁.dgMap (-1 + 1) (dgId R X.fst) = dgId R (F₁.obj X.fst) := F₁.dgMap_dgId X.fst
    have hF2id : F₂.dgMap (-1 + 1) (dgId R X.snd) = dgId R (F₂.obj X.snd) := F₂.dgMap_dgId X.snd
    simp only [z, map_sub, map_add, dgDifferential_dgComp,
      ← F₁.dgMap_dgDifferential, ← F₂.dgMap_dgDifferential,
      hαd, e₂.inv_closed, X.equiv.hom_closed, e₁.d_homotopyLeft, e₂.d_homotopyLeft,
      map_zero, zero_dgComp, dgComp_zero, smul_zero, zero_add, add_zero, Int.negOnePow_zero,
      one_smul, hη₀, dgComp_sub, sub_dgComp, F₁.dgMap_dgComp, F₂.dgMap_dgComp,
      hF1id, hF2id, dgId_dgComp, dgComp_dgId, he₁, he₂]
    have hη' : dgDifferential R (-1) η =
        dgComp R (F₁.dgMap 0 α) Y.equiv.hom (zero_add 0) -
          dgComp R X.equiv.hom (F₂.dgMap 0 β) (zero_add 0) :=
      (sub_eq_zero.mp hηd).symm
    rw [hη', sub_dgComp]
    have ha1 := dgComp_assoc R (F₁.dgMap 0 α) (F₁.dgMap 0 e₁.inv) X.equiv.hom
      (zero_add 0) (zero_add 0) (zero_add 0)
    have ha2 := dgComp_assoc R (F₁.dgMap 0 α) Y.equiv.hom (F₂.dgMap 0 e₂.inv)
      (zero_add 0) (zero_add 0) (zero_add 0)
    have ha3 := dgComp_assoc R X.equiv.hom (F₂.dgMap 0 β) (F₂.dgMap 0 e₂.inv)
      (zero_add 0) (zero_add 0) (zero_add 0)
    rw [← ha1, ← ha2, ha3]
    change dgComp R (dgComp R (F₁.dgMap 0 α) (F₁.dgMap 0 e₁.inv) (zero_add 0)) X.equiv.hom
          (zero_add 0) -
        dgComp R (dgComp R (F₁.dgMap 0 α) Y.equiv.hom (zero_add 0)) (F₂.dgMap 0 e₂.inv)
          (zero_add 0) +
        (dgComp R (dgComp R (F₁.dgMap 0 α) Y.equiv.hom (zero_add 0)) (F₂.dgMap 0 e₂.inv)
          (zero_add 0) -
          dgComp R X.equiv.hom (dgComp R (F₂.dgMap 0 β) (F₂.dgMap 0 e₂.inv) (zero_add 0))
            (zero_add 0)) -
        (dgComp R (dgComp R (F₁.dgMap 0 α) (F₁.dgMap 0 e₁.inv) (zero_add 0)) X.equiv.hom
          (zero_add 0) - X.equiv.hom -
          (dgComp R X.equiv.hom (dgComp R (F₂.dgMap 0 β) (F₂.dgMap 0 e₂.inv) (zero_add 0))
            (zero_add 0) - X.equiv.hom)) = 0
    abel
  let c : DGHom R (-1) (F₁.obj Y.fst) (F₂.obj X.snd) :=
    -dgComp R (F₁.dgMap 0 e₁.inv) z (zero_add (-1))
  have hcd : dgDifferential R (-1) c = 0 := by
    simp only [c, map_neg, dgDifferential_dgComp, ← F₁.dgMap_dgDifferential, e₁.inv_closed,
      map_zero, zero_dgComp, hzd, dgComp_zero, smul_zero, add_zero, neg_zero]
  let ψ : DGHom R 0 Y X := (e₁.inv, e₂.inv, η₀ + c)
  have hψ : ψ ∈ dgCycles R Y X := by
    rw [mem_dgCycles, homotopyPullback_dgDifferential]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact e₁.inv_closed
    · exact e₂.inv_closed
    · change dgComp R (F₁.dgMap 0 e₁.inv) X.equiv.hom (zero_add 0) -
          dgComp R Y.equiv.hom (F₂.dgMap 0 e₂.inv) (zero_add 0) -
          ((dgHomComplex R (F₁.obj Y.fst) (F₂.obj X.snd)).d (-1) 0).hom (η₀ + c) = 0
      have hd_add : ((dgHomComplex R (F₁.obj Y.fst) (F₂.obj X.snd)).d (-1) 0).hom (η₀ + c) =
          dgDifferential R (-1) η₀ + dgDifferential R (-1) c := map_add _ _ _
      rw [hd_add, hcd, add_zero, hη₀, sub_self]
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
      DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]
    let w : DGHom R (-2) (F₁.obj X.fst) (F₂.obj X.snd) :=
      dgComp R (F₁.dgMap (-1) e₁.homotopyLeft) z (by omega : (-1 : ℤ) + (-1) = -2)
    let hLeft : DGHom R (-1) X X := (e₁.homotopyLeft, e₂.homotopyLeft, w)
    refine ⟨hLeft, ?_⟩
    rw [homotopyPullback_dgDifferential, dgCompZero_def, homotopyPullback_dgComp,
      homotopyPullback_dgId]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change dgDifferential R (-1) e₁.homotopyLeft = dgComp R α e₁.inv (zero_add 0) - dgId R X.fst
      rw [e₁.d_homotopyLeft, he₁]
    · change dgDifferential R (-1) e₂.homotopyLeft =
        dgComp R β e₂.inv (zero_add 0) - dgId R X.snd
      rw [e₂.d_homotopyLeft, he₂]
    · change dgComp R (F₁.dgMap (-1) e₁.homotopyLeft) X.equiv.hom (add_zero (-1)) -
          dgComp R X.equiv.hom (F₂.dgMap (-1) e₂.homotopyLeft) (zero_add (-1)) -
          ((dgHomComplex R (F₁.obj X.fst) (F₂.obj X.snd)).d (-2) (-1)).hom w =
        ((0 : ℤ).negOnePow • dgComp R (F₁.dgMap 0 α) (η₀ + c) (zero_add (-1)) +
          dgComp R η (F₂.dgMap 0 e₂.inv) (add_zero (-1))) - 0
      have hF1id : F₁.dgMap (-1 + 1) (dgId R X.fst) = dgId R (F₁.obj X.fst) := F₁.dgMap_dgId X.fst
      have hdw : ((dgHomComplex R (F₁.obj X.fst) (F₂.obj X.snd)).d (-2) (-1)).hom w =
          dgComp R (F₁.dgMap 0 α) (dgComp R (F₁.dgMap 0 e₁.inv) z (zero_add (-1)))
            (zero_add (-1)) - z := by
        change dgDifferential R (-2) w = _
        simp only [w, dgDifferential_dgComp, ← F₁.dgMap_dgDifferential,
          e₁.d_homotopyLeft, hzd, dgComp_zero, smul_zero, add_zero, map_sub, F₁.dgMap_dgComp,
          hF1id, sub_dgComp, dgId_dgComp, he₁]
        rw [dgComp_assoc R (F₁.dgMap 0 α) (F₁.dgMap 0 e₁.inv) z
          (zero_add 0) (zero_add (-1)) (by omega : (0 : ℤ) + 0 + (-1) = -1)]
      rw [hdw, sub_zero, Int.negOnePow_zero, one_smul, dgComp_add]
      simp only [c, z, dgComp_neg]
      abel
  · exact show IsIso e₁.toIso.inv from inferInstance
  · exact show IsIso e₂.toIso.inv from inferInstance

/-- A closed degree-`0` morphism in `HomotopyPullbackDGObj F₁ F₂` is an isomorphism in `H⁰`
whenever its two coordinate projections are isomorphisms in `H⁰(C₁)` and `H⁰(C₂)`. -/
theorem isIso_homOf_homotopyPullbackDG_of_isIso_fst_snd
    {X Y : HomotopyPullbackDGObj F₁ F₂} (φ : DGHom R 0 X Y) (hφ : φ ∈ dgCycles R X Y)
    (h1 : IsIso (DGHomotopyCategory.homOf R φ.1
      ((mem_dgCycles R).mpr (by
        have h := congrArg _root_.Prod.fst ((mem_dgCycles R).mp hφ)
        rw [homotopyPullback_dgDifferential] at h; exact h))))
    (h2 : IsIso (DGHomotopyCategory.homOf R φ.2.1
      ((mem_dgCycles R).mpr (by
        have h := congrArg (fun p ↦ p.2.1) ((mem_dgCycles R).mp hφ)
        rw [homotopyPullback_dgDifferential] at h; exact h)))) :
    IsIso (DGHomotopyCategory.homOf R φ hφ) := by
  obtain ⟨ψ, hψ, hφψ, hψ1, hψ2⟩ := exists_right_inv_in_homotopyPullback F₁ F₂ φ hφ h1 h2
  obtain ⟨φ', hφ', hψφ', _, _⟩ := exists_right_inv_in_homotopyPullback F₁ F₂ ψ hψ hψ1 hψ2
  have heq : DGHomotopyCategory.homOf R φ hφ = DGHomotopyCategory.homOf R φ' hφ' := by
    calc DGHomotopyCategory.homOf R φ hφ
        = DGHomotopyCategory.homOf R φ hφ ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = DGHomotopyCategory.homOf R φ hφ ≫
            (DGHomotopyCategory.homOf R ψ hψ ≫ DGHomotopyCategory.homOf R φ' hφ') := by
          rw [hψφ']
      _ = (DGHomotopyCategory.homOf R φ hφ ≫ DGHomotopyCategory.homOf R ψ hψ) ≫
            DGHomotopyCategory.homOf R φ' hφ' := (Category.assoc _ _ _).symm
      _ = DGHomotopyCategory.homOf R φ' hφ' := by rw [hφψ, Category.id_comp]
  exact ⟨⟨DGHomotopyCategory.homOf R ψ hψ, hφψ, heq ▸ hψφ'⟩⟩

end HomComplex

end HomotopyPullbackConstruction

/-! ### 4. Path differential graded category and diagonal quasi-equivalence -/

section PathDG

variable (R : Type v) [CommRing R] (D : Type u) [DGCategory R D]

/-- Object type of the canonical path differential graded category `PD := D ×_D^h D`. -/
abbrev PathDGObj : Type (max u v) :=
  HomotopyPullbackDGObj
    (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D)
    (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D)

/-- The canonical path differential graded category `PD := D ×_D^h D`. -/
@[expose] noncomputable def pathDG : DGCat.{v, max u v} R :=
  EnrichedCat.of (CochainComplex (ModuleCat.{v} R) ℤ) (PathDGObj R D)

/-- The diagonal embedding `Δ : D → PathDGObj R D` sending `X ↦ (X, X, id_X)` and
`α ↦ (α, α, 0)`. -/
@[expose] noncomputable def pathDGDiag :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D (PathDGObj R D) :=
  let idD := EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D
  EnrichedFunctor.ofDGMap
    (fun X ↦ ⟨X, X, DGHomotopyEquiv.refl R (idD.obj X)⟩)
    (fun {_ _} n ↦
      { toFun := fun α ↦ (α, α, 0)
        map_add' := fun _ _ ↦ by refine Prod.ext rfl (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun _ _ ↦ by refine Prod.ext rfl (Prod.ext rfl (smul_zero _).symm) })
    (fun {X Y} n α ↦ by
      rw [homotopyPullback_dgDifferential]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      symm
      change dgComp R (idD.dgMap n α) (dgId R (idD.obj Y)) (by omega : n + 0 = n + 1 - 1) -
          dgComp R (dgId R (idD.obj X)) (idD.dgMap n α) (by omega : 0 + n = n + 1 - 1) -
          ((dgHomComplex R (idD.obj X) (idD.obj Y)).d (n - 1) (n + 1 - 1)).hom 0 = 0
      rw [map_zero, sub_zero, dgComp_dgId_eq_castDeg, dgId_dgComp_eq_castDeg, sub_self])
    (fun X ↦ by rw [homotopyPullback_dgId]; rfl)
    (fun {X Y Z p q n} α β h ↦ by
      rw [homotopyPullback_dgComp]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      symm
      change p.negOnePow • dgComp R (idD.dgMap p α) (0 : DGHom R (q - 1) (idD.obj Y) (idD.obj Z))
            (by omega : p + (q - 1) = n - 1) +
          dgComp R (0 : DGHom R (p - 1) (idD.obj X) (idD.obj Y)) (idD.dgMap q β)
            (by omega : (p - 1) + q = n - 1) = 0
      rw [dgComp_zero, zero_dgComp, smul_zero, add_zero])

/-- Object action of `pathDGDiag`. -/
@[simp, grind =] theorem pathDGDiag_obj (X : D) :
    (pathDGDiag R D).obj X = ⟨X, X, DGHomotopyEquiv.refl R X⟩ := by
  dsimp only [pathDGDiag]
  exact EnrichedFunctor.ofDGMap_obj _ _ _ _ _ X

/-- Morphism action of `pathDGDiag`. -/
@[simp, grind =] theorem pathDGDiag_dgMap {X Y : D} (n : ℤ) (α : DGHom R n X Y) :
    (pathDGDiag R D).dgMap n α = (α, α, 0) := by
  dsimp only [pathDGDiag]
  exact EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ n α

private lemma castDeg_d {X Y : D} {a b b' : ℤ} (h : b = b') (x : DGHom R a X Y) :
    castDeg R h (((dgHomComplex R X Y).d a b).hom x) = ((dgHomComplex R X Y).d a b').hom x := by
  subst h; exact castDeg_self R rfl _

/-- The diagonal embedding `Δ : D → PathDGObj R D` is a quasi-equivalence of differential graded
categories. -/
theorem pathDG_quasiEquiv : (pathDGDiag R D).IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff_forall]
  refine ⟨?_, ?_⟩
  · rw [isQuasiFullyFaithful_iff_isIso_homologyMap]
    intro X Y n
    refine isIso_homologyMap_of_cycles (pathDGDiag R D) n ?_ ?_
    · intro f _ ⟨u, hu⟩
      rw [pathDGDiag_dgMap, homotopyPullback_d_sub_one] at hu
      exact ⟨u.1, congrArg _root_.Prod.fst hu⟩
    · intro g hg
      let g1 : DGHom R n X Y := g.1
      let g2 : DGHom R n X Y := g.2.1
      let g3 : DGHom R (n - 1) X Y := g.2.2
      rw [homotopyPullback_dgDifferential] at hg
      have hg1 : dgDifferential R n g1 = 0 := congrArg _root_.Prod.fst hg
      have hg3 : dgComp R g1 (dgId R Y) (by omega : n + 0 = n + 1 - 1) -
          dgComp R (dgId R X) g2 (by omega : 0 + n = n + 1 - 1) -
          ((dgHomComplex R X Y).d (n - 1) (n + 1 - 1)).hom g3 = 0 := by
        have h := congrArg (fun p ↦ p.2.2) hg
        simp only [homotopyPullbackDiff, LinearMap.coe_mk, AddHom.coe_mk, id_dgMap] at h
        exact h
      have hcast_eq : ((dgHomComplex R X Y).d (n - 1) n).hom g3 = g1 - g2 := by
        have h1 : castDeg R (add_sub_cancel_right n 1)
            (dgComp R g1 (dgId R Y) (by omega : n + 0 = n + 1 - 1) -
              dgComp R (dgId R X) g2 (by omega : 0 + n = n + 1 - 1) -
              ((dgHomComplex R X Y).d (n - 1) (n + 1 - 1)).hom g3) = 0 := by
          rw [hg3, map_zero]
        simp only [map_sub, dgComp_dgId_eq_castDeg, dgId_dgComp_eq_castDeg,
          castDeg_castDeg, castDeg_self, castDeg_d] at h1
        exact (sub_eq_zero.mp h1).symm
      let u0 : DGHom R (n - 1) ((pathDGDiag R D).obj X) ((pathDGDiag R D).obj Y) := (0, g3, 0)
      refine ⟨g1, hg1, u0, ?_⟩
      rw [homotopyPullback_d_sub_one, pathDGDiag_dgMap]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change ((dgHomComplex R X Y).d (n - 1) n).hom 0 = g1 - g1
        rw [map_zero, sub_self]
      · exact hcast_eq
      · let idD := EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D
        have h3 : dgComp R (idD.dgMap (n - 1) (0 : DGHom R (n - 1) X Y)) (dgId R (idD.obj Y))
              (by omega : (n - 1) + 0 = n - 1) -
            dgComp R (dgId R (idD.obj X)) (idD.dgMap (n - 1) g3)
              (by omega : 0 + (n - 1) = n - 1) -
            ((dgHomComplex R (idD.obj X) (idD.obj Y)).d (n - 1 - 1) (n - 1)).hom 0 =
            (0 : DGHom R (n - 1) (idD.obj X) (idD.obj Y)) - (idD.dgMap (n - 1) g3) := by
          rw [map_zero, map_zero, zero_dgComp, sub_zero, dgId_dgComp]
        have hid : idD.dgMap (n - 1) g3 = g3 := id_dgMap g3
        exact h3.trans (congrArg ((0 : DGHom R (n - 1) X Y) - ·) hid)
  · intro P
    refine ⟨P.fst, ?_⟩
    let idD := EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D
    have hobj : (pathDGDiag R D).obj P.fst =
        ⟨P.fst, P.fst, DGHomotopyEquiv.refl R (idD.obj P.fst)⟩ :=
      pathDGDiag_obj R D P.fst
    rw [hobj]
    let Q : PathDGObj R D := ⟨P.fst, P.fst, DGHomotopyEquiv.refl R (idD.obj P.fst)⟩
    let φ : DGHom R 0 Q P := (dgId R P.fst, P.equiv.hom, 0)
    have hφ : φ ∈ dgCycles R Q P := by
      rw [mem_dgCycles, homotopyPullback_dgDifferential]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact dgDifferential_dgId R P.fst
      · exact P.equiv.hom_closed
      · let e : DGHom R 0 P.fst P.snd := P.equiv.hom
        let e' : DGHom R 0 (idD.obj P.fst) (idD.obj P.snd) := P.equiv.hom
        have h3 : dgComp R (idD.dgMap 0 (dgId R P.fst)) e' (zero_add 0) -
            dgComp R (dgId R (idD.obj P.fst)) (idD.dgMap 0 e) (zero_add 0) -
            ((dgHomComplex R (idD.obj P.fst) (idD.obj P.snd)).d (-1) 0).hom 0 = 0 := by
          rw [map_zero, sub_zero, idD.dgMap_dgId, dgId_dgComp, dgId_dgComp]
          have hid : idD.dgMap 0 e = e' := id_dgMap e
          rw [hid, sub_self]
        exact h3
    have h1 : IsIso (DGHomotopyCategory.homOf R φ.1
        ((mem_dgCycles R).mpr (dgDifferential_dgId R P.fst))) := by
      rw [show DGHomotopyCategory.homOf R φ.1 _ = 𝟙 (DGHomotopyCategory.of R P.fst) from
        DGHomotopyCategory.homOf_dgId R P.fst]
      exact IsIso.id _
    have h2 : IsIso (DGHomotopyCategory.homOf R φ.2.1 P.equiv.hom_mem_dgCycles) :=
      show IsIso P.equiv.toIso.hom from inferInstance
    have : IsIso (DGHomotopyCategory.homOf R φ hφ) :=
      isIso_homOf_homotopyPullbackDG_of_isIso_fst_snd _ _ φ hφ h1 h2
    exact ⟨asIso (DGHomotopyCategory.homOf R φ hφ)⟩

end PathDG

end CategoryTheory.EnrichedFunctor
