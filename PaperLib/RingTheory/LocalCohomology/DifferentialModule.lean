module

public import PaperLib.RingTheory.DifferentialOperator.Localization
public import PaperLib.RingTheory.LocalCohomology.CechComparison
public import PaperLib.RingTheory.MvPowerSeries.DifferentialOperator
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.PowerSeries.Ideal

import PaperLib.RingTheory.LocalCohomology.Principal
import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Compatible Differential-Operator Module Structure on Čech and Local Cohomology

Let `R` be a commutative ring and `A` a commutative `R`-algebra. Extending each finite-order
differential operator `P ∈ DifferentialOperator.endSubalgebra R A` along the Čech localizations
`LocalizedModule (cechSubmonoid f S) A` via `DifferentialOperator.localizedModuleEnd` yields a
componentwise `R`-algebra action on Čech cochains `CechCochain f A p` commuting with `cechDiff`
and with order-embedding restrictions `cechEmbedCochain`. Passing to cohomology equips
`((cechCohomology f p).obj (ModuleCat.of A A))` and, over `[IsNoetherianRing A]`, every
Grothendieck local cohomology module `((localCohomology I i).obj (ModuleCat.of A A))` (transported
along `canonicalCechLinearEquiv` via the chosen generating tuple `idealGenTuple I`) with compatible
left module structures over both `DifferentialOperator.endSubalgebra R A` and
`DifferentialOperator.derivationMulSubalgebra R A`. Over characteristic-zero fields `K`, every
nontrivial left `D`-module over `K[X]` or `MvPowerSeries σ K` has zero annihilator.

## Main declarations

- `localCohomology.cechCochainEndAlgHom`, `localCohomology.cechCohomologyEndRingHom`,
  `localCohomology.instModuleEndSubalgebraCechCohomologyObj`,
  `localCohomology.instIsCompatibleEndModuleCechCohomologyObj`,
  `localCohomology.instModuleDerivationMulSubalgebraCechCohomologyObj`,
  `localCohomology.instIsCompatibleModuleCechCohomologyObj`,
  `localCohomology.cechCohomologyEndAlgHom`: compatible `D`-module structures on Čech cochains and
  Čech cohomology.
- `localCohomology.canonicalCechLinearEquiv`, `localCohomology.endSubalgebraRingHom`,
  `localCohomology.instModuleEndSubalgebraObj`, `localCohomology.instIsCompatibleEndModuleObj`,
  `localCohomology.instModuleDerivationMulSubalgebraObj`,
  `localCohomology.instIsCompatibleModuleObj`, `localCohomology.endSubalgebraAlgHom`,
  `localCohomology.derivationMulSubalgebraAlgHom`: canonical compatible `D`-module structures and
  `R`-algebra endomorphism homomorphisms on Grothendieck local cohomology over Noetherian rings.
- `DifferentialOperator.exists_lsmulEndSubalgebra_mem_annihilator_of_ne_zero`,
  `DifferentialOperator.exists_lsmul_mem_annihilator_of_ne_zero`,
  `DifferentialOperator.annihilator_derivationMulSubalgebra_polynomial_eq_bot`,
  `DifferentialOperator.annihilator_derivationMulSubalgebra_mvPowerSeries_eq_bot`,
  `localCohomology.nontrivial_one_span_singleton_of_isSMulRegular`: order-filtration annihilator
  reduction, faithfulness, and principal witnesses over `ℚ[X]` and `ℚ⟦X⟧`.
-/

public section

universe u

open CategoryTheory

namespace localCohomology

/-! ### 1. Compatible `D`-module action on Čech cochains and Čech cohomology -/

section CechDifferentialModule

private lemma map_neg_one_pow_smul {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (φ : F)
    (e : ℕ) (y : M) : φ (((-1 : A) ^ e) • y) = ((-1 : A) ^ e) • φ y := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', mul_smul, neg_one_smul, map_neg, ih, mul_smul, neg_one_smul]

private lemma subalgebra_inclusion_lsmulAlgHom {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (a : A) :
    Subalgebra.inclusion (DifferentialOperator.derivationMulSubalgebra_le_endSubalgebra R A)
      (DifferentialOperator.lsmulAlgHom R A a) =
      DifferentialOperator.lsmulEndSubalgebraAlgHom R A a :=
  DFunLike.congr_fun (DifferentialOperator.inclusion_comp_lsmulAlgHom R A) a

private lemma isScalarTower_endSubalgebra_of_isCompatible (R A M : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module (DifferentialOperator.endSubalgebra R A) M]
    [DifferentialOperator.IsCompatibleEndModule R A M] :
    IsScalarTower R (DifferentialOperator.endSubalgebra R A) M :=
  ⟨fun r P m ↦ by
    have hr : r • P = DifferentialOperator.lsmulEndSubalgebraAlgHom R A (algebraMap R A r) * P :=
      Subtype.ext <| LinearMap.ext fun a ↦ by simp [Algebra.smul_def, mul_apply_eq_comp]
    rw [hr, mul_smul, DifferentialOperator.lsmulEndSubalgebraAlgHom_smul, algebraMap_smul]⟩

private lemma smulCommClass_endSubalgebra_of_isCompatible (R A M : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module (DifferentialOperator.endSubalgebra R A) M]
    [DifferentialOperator.IsCompatibleEndModule R A M] :
    SMulCommClass (DifferentialOperator.endSubalgebra R A) R M :=
  let _ := isScalarTower_endSubalgebra_of_isCompatible R A M
  ⟨fun P r m ↦ by
    rw [← algebraMap_smul (DifferentialOperator.endSubalgebra R A) r m, ← mul_smul,
      ← Algebra.commutes r P, mul_smul, algebraMap_smul]⟩

private lemma isScalarTower_derivationMulSubalgebra_of_isCompatible (R A M : Type*) [CommRing R]
    [CommRing A] [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module (DifferentialOperator.derivationMulSubalgebra R A) M]
    [DifferentialOperator.IsCompatibleModule R A M] :
    IsScalarTower R (DifferentialOperator.derivationMulSubalgebra R A) M :=
  ⟨fun r P m ↦ by
    have hr : r • P = DifferentialOperator.lsmulAlgHom R A (algebraMap R A r) * P :=
      Subtype.ext <| LinearMap.ext fun a ↦ by simp [Algebra.smul_def, mul_apply_eq_comp]
    rw [hr, mul_smul, DifferentialOperator.lsmulAlgHom_smul, algebraMap_smul]⟩

private lemma smulCommClass_derivationMulSubalgebra_of_isCompatible (R A M : Type*) [CommRing R]
    [CommRing A] [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module (DifferentialOperator.derivationMulSubalgebra R A) M]
    [DifferentialOperator.IsCompatibleModule R A M] :
    SMulCommClass (DifferentialOperator.derivationMulSubalgebra R A) R M :=
  let _ := isScalarTower_derivationMulSubalgebra_of_isCompatible R A M
  ⟨fun P r m ↦ by
    rw [← algebraMap_smul (DifferentialOperator.derivationMulSubalgebra R A) r m, ← mul_smul,
      ← Algebra.commutes r P, mul_smul, algebraMap_smul]⟩

/-- Every Čech localization transition map `cechTransition f hTS A` commutes with
`DifferentialOperator.localizedModuleEnd`. -/
theorem cechTransition_localizedModuleEnd (R : Type*) [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {J : Type*} (f : J → A) {T S : Finset J} (hTS : T ⊆ S)
    (P : DifferentialOperator.endSubalgebra R A) (x : LocalizedModule (cechSubmonoid f T) A) :
    cechTransition f hTS A (DifferentialOperator.localizedModuleEnd R A (cechSubmonoid f T) P x) =
      DifferentialOperator.localizedModuleEnd R A (cechSubmonoid f S) P
        (cechTransition f hTS A x) :=
  DifferentialOperator.map_localizedModuleEnd_of_map_mk_one R A (cechTransition f hTS A)
    (cechTransition_mk_one f hTS A 1) P x

section CechCocycleAPI

variable {A : Type u} [CommRing A] {J : Type} [LinearOrder J] (f : J → A)
  (M : Type u) [AddCommGroup M] [Module A M]

/-- Degree-`p` Čech coboundary submodule (`⊥` in degree `0`, `range d^q` in degree `q + 1`). -/
noncomputable def cechCoboundary : ∀ p : ℕ, Submodule A (CechCochain f M p)
  | 0 => ⊥
  | q + 1 => LinearMap.range (cechDiff f M q)

/-- Degree-`0` unfolding of `localCohomology.cechCoboundary`. -/
@[simp, grind =] theorem cechCoboundary_zero : cechCoboundary f M 0 = ⊥ := by rfl

/-- Degree-`(q + 1)` unfolding of `localCohomology.cechCoboundary`. -/
@[simp, grind =] theorem cechCoboundary_succ (q : ℕ) :
    cechCoboundary f M (q + 1) = LinearMap.range (cechDiff f M q) := by rfl

private lemma cechComplex_d_comp_equiv (n : ℕ) :
    (((cechComplex f).obj (ModuleCat.of A M)).d n (n + 1)) ≫
        (cechComplexXEquiv f (ModuleCat.of A M) (n + 1)).toModuleIso.hom =
      (cechComplexXEquiv f (ModuleCat.of A M) n).toModuleIso.hom ≫
        ModuleCat.ofHom (cechDiff f M n) := by
  apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, cechComplex_obj_d]; rfl

private lemma mem_ker_cechDiff_iff_d_eq_zero (n : ℕ) (z : CechCochain f M n) :
    z ∈ LinearMap.ker (cechDiff f M n) ↔
      (((cechComplex f).obj (ModuleCat.of A M)).d n (n + 1))
        ((cechComplexXEquiv f (ModuleCat.of A M) n).toModuleIso.inv z) = 0 :=
  (((cechComplex f).obj (ModuleCat.of A M)).moduleCat_d_inv_eq_zero_iff
    (e := fun p ↦ (cechComplexXEquiv f (ModuleCat.of A M) p).toModuleIso)
    (fun p ↦ cechDiff f M p) (cechComplex_d_comp_equiv f M) z).symm

private lemma mem_cechCoboundary_iff_exists_d (n : ℕ) (z : CechCochain f M n) :
    z ∈ cechCoboundary f M n ↔
      ∃ y : (((cechComplex f).obj (ModuleCat.of A M)).X ((ComplexShape.up ℕ).prev n)),
        (((cechComplex f).obj (ModuleCat.of A M)).d ((ComplexShape.up ℕ).prev n) n) y =
          (cechComplexXEquiv f (ModuleCat.of A M) n).toModuleIso.inv z :=
  ((cechComplex f).obj (ModuleCat.of A M)).moduleCat_mem_iff_exists_d_eq_inv
    (e := fun p ↦ (cechComplexXEquiv f (ModuleCat.of A M) p).toModuleIso)
    (cechCoboundary f M) (fun p ↦ cechDiff f M p) (cechComplex_d_comp_equiv f M)
    (cechCoboundary_zero f M) (cechCoboundary_succ f M) n z

/-- Canonical `A`-linear Čech cocycle cohomology-class projection. -/
noncomputable def cechCocycleClass (p : ℕ) :
    LinearMap.ker (cechDiff f M p) →ₗ[A] ((cechCohomology f p).obj (ModuleCat.of A M)) :=
  ((cechComplex f).obj (ModuleCat.of A M)).moduleCatCohomologyClassOfIso
    (fun n ↦ CechCochain f M n) (fun n ↦ LinearMap.ker (cechDiff f M n))
    (fun n ↦ (cechComplexXEquiv f (ModuleCat.of A M) n).toModuleIso)
    (mem_ker_cechDiff_iff_d_eq_zero f M) p

/-- Surjectivity of `localCohomology.cechCocycleClass`. -/
theorem cechCocycleClass_surjective (p : ℕ) : Function.Surjective (cechCocycleClass f M p) :=
  ((cechComplex f).obj (ModuleCat.of A M)).moduleCatCohomologyClassOfIso_surjective
    (fun n ↦ CechCochain f M n) (fun n ↦ LinearMap.ker (cechDiff f M n))
    (fun n ↦ (cechComplexXEquiv f (ModuleCat.of A M) n).toModuleIso)
    (mem_ker_cechDiff_iff_d_eq_zero f M) p

/-- A Čech cocycle has zero cohomology class if and only if it lies in `cechCoboundary f M p`. -/
@[simp, grind =] theorem cechCocycleClass_eq_zero_iff (p : ℕ) (z : LinearMap.ker (cechDiff f M p)) :
    cechCocycleClass f M p z = 0 ↔ z.1 ∈ cechCoboundary f M p :=
  ((cechComplex f).obj (ModuleCat.of A M)).moduleCatCohomologyClassOfIso_eq_zero_iff
    (fun n ↦ CechCochain f M n) (fun n ↦ LinearMap.ker (cechDiff f M n)) (cechCoboundary f M)
    (fun n ↦ (cechComplexXEquiv f (ModuleCat.of A M) n).toModuleIso)
    (mem_ker_cechDiff_iff_d_eq_zero f M) (mem_cechCoboundary_iff_exists_d f M) p z

end CechCocycleAPI

section CechCochainAction

variable (R : Type*) [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {J : Type}
  (f : J → A) (p : ℕ)

/-- Componentwise `R`-algebra homomorphism from `DifferentialOperator.endSubalgebra R A` to
`R`-linear endomorphisms of degree-`p` Čech cochains `CechCochain f A p`. -/
noncomputable def cechCochainEndAlgHom :
    DifferentialOperator.endSubalgebra R A →ₐ[R] Module.End R (CechCochain f A p) where
  toFun P :=
    { toFun := fun c S ↦
        DifferentialOperator.localizedModuleEnd R A (cechSubmonoid f S.1) P (c S)
      map_add' := fun c₁ c₂ ↦ funext fun S ↦ map_add _ (c₁ S) (c₂ S)
      map_smul' := fun r c ↦ funext fun S ↦ map_smul _ r (c S) }
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, one_apply_eq_self]
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp]
  map_zero' := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_zero, LinearMap.zero_apply, Pi.zero_apply]
  map_add' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, Pi.add_apply]
  commutes' r := LinearMap.ext fun c ↦ funext fun S ↦ by
    change DifferentialOperator.localizedModuleEnd R A (cechSubmonoid f S.1)
        (algebraMap R _ r) (c S) = r • c S
    rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- Defining equation for `localCohomology.cechCochainEndAlgHom`. -/
theorem cechCochainEndAlgHom_def (P : DifferentialOperator.endSubalgebra R A) :
    cechCochainEndAlgHom R f p P =
      { toFun := fun c S ↦
          DifferentialOperator.localizedModuleEnd R A (cechSubmonoid f S.1) P (c S)
        map_add' := fun c₁ c₂ ↦ funext fun S ↦ map_add _ (c₁ S) (c₂ S)
        map_smul' := fun r c ↦ funext fun S ↦ map_smul _ r (c S) } := by rfl

/-- Pointwise evaluation of `localCohomology.cechCochainEndAlgHom` at `S`. -/
@[simp, grind =] theorem cechCochainEndAlgHom_apply (P : DifferentialOperator.endSubalgebra R A)
    (c : CechCochain f A p) (S : {S : Finset J // S.card = p}) :
    cechCochainEndAlgHom R f p P c S =
      DifferentialOperator.localizedModuleEnd R A (cechSubmonoid f S.1) P (c S) := by rfl

/-- Left multiplications `lsmulEndSubalgebraAlgHom R A a` act on Čech cochains by `a • ·`. -/
@[simp, grind =] theorem cechCochainEndAlgHom_lsmulEndSubalgebraAlgHom_apply (a : A)
    (c : CechCochain f A p) :
    cechCochainEndAlgHom R f p (DifferentialOperator.lsmulEndSubalgebraAlgHom R A a) c = a • c :=
  funext fun S ↦
    DifferentialOperator.localizedModuleEnd_lsmulEndSubalgebraAlgHom_apply (cechSubmonoid f S.1)
      a (c S)

end CechCochainAction

section CechExplicitR

variable (R : Type*) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
  {J : Type} [LinearOrder J] (f : J → A) (p : ℕ)

/-- **Commutation of Čech coboundaries with `cechCochainEndAlgHom`.** -/
theorem cechDiff_cechCochainEndAlgHom_apply (P : DifferentialOperator.endSubalgebra R A)
    (c : CechCochain f A p) :
    cechDiff f A p (cechCochainEndAlgHom R f p P c) =
      cechCochainEndAlgHom R f (p + 1) P (cechDiff f A p c) := by
  funext S; simp only [cechDiff_apply, cechCochainEndAlgHom_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_neg_one_pow_smul, cechTransition_localizedModuleEnd]

/-- `cechCochainEndAlgHom R f p P` preserves Čech cocycles `LinearMap.ker (cechDiff f A p)`. -/
theorem cechCochainEndAlgHom_mem_ker_cechDiff (P : DifferentialOperator.endSubalgebra R A)
    (z : LinearMap.ker (cechDiff f A p)) :
    cechCochainEndAlgHom R f p P z.1 ∈ LinearMap.ker (cechDiff f A p) := by
  rw [LinearMap.mem_ker, cechDiff_cechCochainEndAlgHom_apply, LinearMap.mem_ker.mp z.2, map_zero]

private lemma cechCochainEndAlgHom_mem_cechCoboundary (P : DifferentialOperator.endSubalgebra R A)
    {c : CechCochain f A p} (hc : c ∈ cechCoboundary f A p) :
    cechCochainEndAlgHom R f p P c ∈ cechCoboundary f A p := by
  cases p with
  | zero => rw [cechCoboundary_zero, Submodule.mem_bot] at hc ⊢; rw [hc, map_zero]
  | succ q =>
    obtain ⟨b, rfl⟩ := hc
    exact ⟨cechCochainEndAlgHom R f q P b, cechDiff_cechCochainEndAlgHom_apply R f q P b⟩

private noncomputable def cechCocycleEndIntLinearMap
    (P : DifferentialOperator.endSubalgebra R A) :
    LinearMap.ker (cechDiff f A p) →ₗ[ℤ] ((cechCohomology f p).obj (ModuleCat.of A A)) where
  toFun z := cechCocycleClass f A p
    ⟨cechCochainEndAlgHom R f p P z.1, cechCochainEndAlgHom_mem_ker_cechDiff R f p P z⟩
  map_add' z w := by
    rw [show (⟨cechCochainEndAlgHom R f p P (z + w).1, _⟩ : LinearMap.ker (cechDiff f A p)) =
      ⟨cechCochainEndAlgHom R f p P z.1, cechCochainEndAlgHom_mem_ker_cechDiff R f p P z⟩ +
        ⟨cechCochainEndAlgHom R f p P w.1, cechCochainEndAlgHom_mem_ker_cechDiff R f p P w⟩ from
      Subtype.ext (map_add _ z.1 w.1), map_add]
  map_smul' n z := by
    rw [show (⟨cechCochainEndAlgHom R f p P (n • z).1, _⟩ : LinearMap.ker (cechDiff f A p)) =
      n • ⟨cechCochainEndAlgHom R f p P z.1, cechCochainEndAlgHom_mem_ker_cechDiff R f p P z⟩ from
      Subtype.ext (map_zsmul (cechCochainEndAlgHom R f p P) n z.1), map_zsmul, RingHom.id_apply]

private lemma ker_cechCocycleClass_le_ker_cechCocycleEndIntLinearMap
    (P : DifferentialOperator.endSubalgebra R A) :
    LinearMap.ker ((cechCocycleClass f A p).restrictScalars ℤ) ≤
      LinearMap.ker (cechCocycleEndIntLinearMap R f p P) := fun _ hz ↦ by
  rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, cechCocycleClass_eq_zero_iff] at hz
  exact LinearMap.mem_ker.mpr <| (cechCocycleClass_eq_zero_iff f A p _).mpr
    (cechCochainEndAlgHom_mem_cechCoboundary R f p P hz)

private noncomputable def cechCohomologyEndIntLinearMap
    (P : DifferentialOperator.endSubalgebra R A) :
    Module.End ℤ ((cechCohomology f p).obj (ModuleCat.of A A)) :=
  (Submodule.liftQ (LinearMap.ker ((cechCocycleClass f A p).restrictScalars ℤ))
    (cechCocycleEndIntLinearMap R f p P)
    (ker_cechCocycleClass_le_ker_cechCocycleEndIntLinearMap R f p P)).comp
    (((cechCocycleClass f A p).restrictScalars ℤ).quotKerEquivOfSurjective
      (cechCocycleClass_surjective f A p)).symm.toLinearMap

private lemma cechCohomologyEndIntLinearMap_cechCocycleClass
    (P : DifferentialOperator.endSubalgebra R A) (z : LinearMap.ker (cechDiff f A p)) :
    cechCohomologyEndIntLinearMap R f p P (cechCocycleClass f A p z) =
      cechCocycleClass f A p
        ⟨cechCochainEndAlgHom R f p P z.1, cechCochainEndAlgHom_mem_ker_cechDiff R f p P z⟩ := by
  let π := (cechCocycleClass f A p).restrictScalars ℤ
  change (Submodule.liftQ (LinearMap.ker π) (cechCocycleEndIntLinearMap R f p P)
      (ker_cechCocycleClass_le_ker_cechCocycleEndIntLinearMap R f p P))
    ((π.quotKerEquivOfSurjective (cechCocycleClass_surjective f A p)).symm (π z)) = _
  rw [π.quotKerEquivOfSurjective_symm_apply (cechCocycleClass_surjective f A p) z,
    Submodule.liftQ_apply]
  rfl

/-- Canonical unital ring homomorphism from `DifferentialOperator.endSubalgebra R A` to
`Module.End ℤ ((cechCohomology f p).obj (ModuleCat.of A A))`. -/
noncomputable def cechCohomologyEndRingHom :
    DifferentialOperator.endSubalgebra R A →+*
      Module.End ℤ ((cechCohomology f p).obj (ModuleCat.of A A)) where
  toFun := cechCohomologyEndIntLinearMap R f p
  map_one' := LinearMap.ext fun w ↦ by
    obtain ⟨z, rfl⟩ := cechCocycleClass_surjective f A p w
    rw [cechCohomologyEndIntLinearMap_cechCocycleClass, one_apply_eq_self]
    exact congrArg _ (Subtype.ext (by simp))
  map_mul' P Q := LinearMap.ext fun w ↦ by
    obtain ⟨z, rfl⟩ := cechCocycleClass_surjective f A p w
    simp only [mul_apply_eq_comp, cechCohomologyEndIntLinearMap_cechCocycleClass]
    exact congrArg _ (Subtype.ext (by simp [mul_apply_eq_comp]))
  map_zero' := LinearMap.ext fun w ↦ by
    obtain ⟨z, rfl⟩ := cechCocycleClass_surjective f A p w
    rw [cechCohomologyEndIntLinearMap_cechCocycleClass, LinearMap.zero_apply,
      show (⟨cechCochainEndAlgHom R f p 0 z.1, _⟩ : LinearMap.ker (cechDiff f A p)) = 0 from
        Subtype.ext (by simp), map_zero]
  map_add' P Q := LinearMap.ext fun w ↦ by
    obtain ⟨z, rfl⟩ := cechCocycleClass_surjective f A p w
    simp only [LinearMap.add_apply, cechCohomologyEndIntLinearMap_cechCocycleClass]
    rw [← map_add]; exact congrArg _ (Subtype.ext (by simp))

/-- Action of `cechCohomologyEndRingHom` on a Čech cocycle class. -/
@[simp, grind =] theorem cechCohomologyEndRingHom_cechCocycleClass
    (P : DifferentialOperator.endSubalgebra R A) (z : LinearMap.ker (cechDiff f A p)) :
    cechCohomologyEndRingHom R f p P (cechCocycleClass f A p z) =
      cechCocycleClass f A p
        ⟨cechCochainEndAlgHom R f p P z.1, cechCochainEndAlgHom_mem_ker_cechDiff R f p P z⟩ :=
  cechCohomologyEndIntLinearMap_cechCocycleClass R f p P z

/-- Canonical unital ring homomorphism from `DifferentialOperator.derivationMulSubalgebra R A` to
`Module.End ℤ ((cechCohomology f p).obj (ModuleCat.of A A))`. -/
noncomputable def cechCohomologyDerivationMulRingHom :
    DifferentialOperator.derivationMulSubalgebra R A →+*
      Module.End ℤ ((cechCohomology f p).obj (ModuleCat.of A A)) :=
  (cechCohomologyEndRingHom R f p).comp
    (Subalgebra.inclusion (DifferentialOperator.derivationMulSubalgebra_le_endSubalgebra R A))

/-- Defining equation for `localCohomology.cechCohomologyDerivationMulRingHom`. -/
theorem cechCohomologyDerivationMulRingHom_def :
    cechCohomologyDerivationMulRingHom R f p =
      (cechCohomologyEndRingHom R f p).comp (Subalgebra.inclusion
        (DifferentialOperator.derivationMulSubalgebra_le_endSubalgebra R A)) := by rfl

end CechExplicitR

/-- **Commutation of order-embedding restrictions `cechEmbedCochain` with
`cechCochainEndAlgHom`.** -/
theorem cechEmbedCochain_cechCochainEndAlgHom_apply (R : Type*) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂] (f : J₂ → A)
    (e : J₁ ↪o J₂) (p : ℕ) (P : DifferentialOperator.endSubalgebra R A)
    (c : CechCochain f A p) :
    cechEmbedCochain f e A p (cechCochainEndAlgHom R f p P c) =
      cechCochainEndAlgHom R (f ∘ e) p P (cechEmbedCochain f e A p c) := by
  funext T
  rw [cechEmbedCochain_apply, cechCochainEndAlgHom_apply, cechCochainEndAlgHom_apply,
    cechEmbedCochain_apply]
  exact DifferentialOperator.map_localizedModuleEnd_of_map_mk_one R A
    (LocalizedModule.awayMapOfDvd (dvd_of_eq (cechProd_map_orderEmbedding f e T.1)) A)
    (LocalizedModule.awayMapOfDvd_mk_one _ A 1) P
    (c ⟨T.1.map e.toEmbedding, (Finset.card_map _).trans T.2⟩)

section CechImplicitR

variable {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
  {J : Type} [LinearOrder J] (f : J → A) (p : ℕ)

/-- Canonical left `DifferentialOperator.endSubalgebra R A`-module on Čech cohomology. -/
noncomputable instance instModuleEndSubalgebraCechCohomologyObj :
    Module (DifferentialOperator.endSubalgebra R A)
      ((cechCohomology f p).obj (ModuleCat.of A A)) :=
  Module.compHom ((cechCohomology f p).obj (ModuleCat.of A A)) (cechCohomologyEndRingHom R f p)

/-- Scalar action formula for `DifferentialOperator.endSubalgebra R A` on a Čech cocycle class. -/
@[simp, grind =] theorem endSubalgebra_smul_cechCocycleClass
    (P : DifferentialOperator.endSubalgebra R A) (z : LinearMap.ker (cechDiff f A p)) :
    P • cechCocycleClass f A p z =
      cechCocycleClass f A p
        ⟨cechCochainEndAlgHom R f p P z.1, cechCochainEndAlgHom_mem_ker_cechDiff R f p P z⟩ :=
  cechCohomologyEndRingHom_cechCocycleClass R f p P z

/-- Compatibility of the `endSubalgebra R A`-action on Čech cohomology with `A`-scalars. -/
instance instIsCompatibleEndModuleCechCohomologyObj :
    DifferentialOperator.IsCompatibleEndModule R A
      ((cechCohomology f p).obj (ModuleCat.of A A)) where
  lsmulEndSubalgebraAlgHom_smul' a w := by
    obtain ⟨z, rfl⟩ := cechCocycleClass_surjective f A p w
    rw [endSubalgebra_smul_cechCocycleClass,
      show (⟨cechCochainEndAlgHom R f p (DifferentialOperator.lsmulEndSubalgebraAlgHom R A a)
          z.1, _⟩ : LinearMap.ker (cechDiff f A p)) = a • z from
        Subtype.ext (cechCochainEndAlgHom_lsmulEndSubalgebraAlgHom_apply R f p a z.1),
      map_smul]

/-- Canonical left `DifferentialOperator.derivationMulSubalgebra R A`-module on Čech cohomology. -/
noncomputable instance instModuleDerivationMulSubalgebraCechCohomologyObj :
    Module (DifferentialOperator.derivationMulSubalgebra R A)
      ((cechCohomology f p).obj (ModuleCat.of A A)) :=
  Module.compHom ((cechCohomology f p).obj (ModuleCat.of A A))
    (cechCohomologyDerivationMulRingHom R f p)

/-- Inclusion `derivationMulSubalgebra R A ↪ endSubalgebra R A` preserves Čech cohomology action. -/
@[simp, grind =] theorem subalgebra_inclusion_smul_cechCohomologyObj
    (P : DifferentialOperator.derivationMulSubalgebra R A)
    (w : (cechCohomology f p).obj (ModuleCat.of A A)) :
    Subalgebra.inclusion (DifferentialOperator.derivationMulSubalgebra_le_endSubalgebra R A) P •
        w = P • w := by rfl

/-- Compatibility of the `derivationMulSubalgebra R A`-action on Čech cohomology with `A`. -/
instance instIsCompatibleModuleCechCohomologyObj :
    DifferentialOperator.IsCompatibleModule R A
      ((cechCohomology f p).obj (ModuleCat.of A A)) where
  lsmulAlgHom_smul' a w := by
    rw [← subalgebra_inclusion_smul_cechCohomologyObj, subalgebra_inclusion_lsmulAlgHom,
      DifferentialOperator.lsmulEndSubalgebraAlgHom_smul]

section CechTower

variable [Module R ((cechCohomology f p).obj (ModuleCat.of A A))]
  [IsScalarTower R A ((cechCohomology f p).obj (ModuleCat.of A A))]

/-- Scalar tower `R → endSubalgebra R A → cechCohomology`. -/
instance instIsScalarTowerEndSubalgebraCechCohomologyObj :
    IsScalarTower R (DifferentialOperator.endSubalgebra R A)
      ((cechCohomology f p).obj (ModuleCat.of A A)) :=
  isScalarTower_endSubalgebra_of_isCompatible R A ((cechCohomology f p).obj (ModuleCat.of A A))

/-- Commutativity of `endSubalgebra R A` and `R` scalars on Čech cohomology. -/
instance instSMulCommClassEndSubalgebraCechCohomologyObj :
    SMulCommClass (DifferentialOperator.endSubalgebra R A) R
      ((cechCohomology f p).obj (ModuleCat.of A A)) :=
  smulCommClass_endSubalgebra_of_isCompatible R A ((cechCohomology f p).obj (ModuleCat.of A A))

/-- Scalar tower `R → derivationMulSubalgebra R A → cechCohomology`. -/
instance instIsScalarTowerDerivationMulSubalgebraCechCohomologyObj :
    IsScalarTower R (DifferentialOperator.derivationMulSubalgebra R A)
      ((cechCohomology f p).obj (ModuleCat.of A A)) :=
  isScalarTower_derivationMulSubalgebra_of_isCompatible R A
    ((cechCohomology f p).obj (ModuleCat.of A A))

/-- Commutativity of `derivationMulSubalgebra R A` and `R` scalars on Čech cohomology. -/
instance instSMulCommClassDerivationMulSubalgebraCechCohomologyObj :
    SMulCommClass (DifferentialOperator.derivationMulSubalgebra R A) R
      ((cechCohomology f p).obj (ModuleCat.of A A)) :=
  smulCommClass_derivationMulSubalgebra_of_isCompatible R A
    ((cechCohomology f p).obj (ModuleCat.of A A))

end CechTower

end CechImplicitR

section CechEndAlgHom

variable (R : Type*) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
  {J : Type} [LinearOrder J] (f : J → A) (p : ℕ)

section WithModuleR

variable [Module R ((cechCohomology f p).obj (ModuleCat.of A A))]
  [IsScalarTower R A ((cechCohomology f p).obj (ModuleCat.of A A))]

/-- Canonical `R`-algebra homomorphism `endSubalgebra R A →ₐ[R] End_R(cechCohomology)`. -/
noncomputable def cechCohomologyEndAlgHom :
    DifferentialOperator.endSubalgebra R A →ₐ[R]
      Module.End R ((cechCohomology f p).obj (ModuleCat.of A A)) :=
  Algebra.lsmul R R ((cechCohomology f p).obj (ModuleCat.of A A))

/-- Defining equation for `localCohomology.cechCohomologyEndAlgHom`. -/
theorem cechCohomologyEndAlgHom_def :
    cechCohomologyEndAlgHom R f p =
      Algebra.lsmul R R ((cechCohomology f p).obj (ModuleCat.of A A)) := by rfl

/-- Pointwise evaluation of `localCohomology.cechCohomologyEndAlgHom`. -/
@[simp, grind =] theorem cechCohomologyEndAlgHom_apply
    (P : DifferentialOperator.endSubalgebra R A)
    (w : (cechCohomology f p).obj (ModuleCat.of A A)) :
    cechCohomologyEndAlgHom R f p P w = P • w := by rfl

end WithModuleR

/-- Canonical `R`-algebra homomorphism into `End_R` of scalar-restricted Čech cohomology. -/
noncomputable def cechCohomologyRestrictScalarsEndAlgHom :
    DifferentialOperator.endSubalgebra R A →ₐ[R]
      Module.End R ((ModuleCat.restrictScalars (algebraMap R A)).obj
        ((cechCohomology f p).obj (ModuleCat.of A A))) :=
  let H := (cechCohomology f p).obj (ModuleCat.of A A)
  let _ : Module R H := Module.compHom H (algebraMap R A)
  have : IsScalarTower R A H := IsScalarTower.of_compHom R A H
  cechCohomologyEndAlgHom R f p

/-- Pointwise evaluation of `localCohomology.cechCohomologyRestrictScalarsEndAlgHom`. -/
@[simp, grind =] theorem cechCohomologyRestrictScalarsEndAlgHom_apply
    (P : DifferentialOperator.endSubalgebra R A)
    (w : (ModuleCat.restrictScalars (algebraMap R A)).obj
      ((cechCohomology f p).obj (ModuleCat.of A A))) :
    cechCohomologyRestrictScalarsEndAlgHom R f p P w =
      (P • (show (cechCohomology f p).obj (ModuleCat.of A A) from w) :
        (cechCohomology f p).obj (ModuleCat.of A A)) := by rfl

end CechEndAlgHom

end CechDifferentialModule

/-! ### 2. Canonical compatible `D`-module structure on Grothendieck local cohomology -/

section LocalCohomologyDifferentialModule

section IdealGen

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

private noncomputable def idealGenFinset : Finset A :=
  (isNoetherian_def.mp ‹IsNoetherianRing A› I).choose

private lemma span_idealGenFinset : Ideal.span (idealGenFinset I : Set A) = I :=
  (isNoetherian_def.mp ‹IsNoetherianRing A› I).choose_spec

/-- Cardinality of the canonical finite generating set of `I : Ideal A` over Noetherian `A`. -/
noncomputable def idealGenCard : ℕ := (idealGenFinset I).card

/-- Canonical finite generating tuple `Fin (idealGenCard I) → A` of `I` over Noetherian `A`. -/
noncomputable def idealGenTuple : Fin (idealGenCard I) → A :=
  fun k ↦ ((idealGenFinset I).equivFin.symm k).1

/-- The range of `localCohomology.idealGenTuple I` spans `I`. -/
theorem span_range_idealGenTuple : Ideal.span (Set.range (idealGenTuple I)) = I := by
  have hrange : Set.range (idealGenTuple I) = (idealGenFinset I : Set A) := by
    ext x; simp only [Set.mem_range, idealGenTuple, Finset.mem_coe]
    refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ ((idealGenFinset I).equivFin.symm k).2, fun hx ↦ ?_⟩
    exact ⟨(idealGenFinset I).equivFin ⟨x, hx⟩,
      congrArg Subtype.val ((idealGenFinset I).equivFin.symm_apply_apply ⟨x, hx⟩)⟩
  rw [hrange, span_idealGenFinset]

/-- Canonical `A`-linear Grothendieck–Čech equivalence over `[IsNoetherianRing A]`. -/
noncomputable def canonicalCechLinearEquiv (i : ℕ) (M : ModuleCat.{u} A) :
    ((localCohomology I i).obj M) ≃ₗ[A] ((cechCohomology (idealGenTuple I) i).obj M) :=
  ((isoCechOfSpanEq (idealGenTuple I) (span_range_idealGenTuple I) i).app M).toLinearEquiv

/-- Defining equation for `localCohomology.canonicalCechLinearEquiv`. -/
theorem canonicalCechLinearEquiv_def (i : ℕ) (M : ModuleCat.{u} A) :
    canonicalCechLinearEquiv I i M =
      ((isoCechOfSpanEq (idealGenTuple I) (span_range_idealGenTuple I) i).app M).toLinearEquiv :=
  by rfl

end IdealGen

section LocalExplicitR

variable (R : Type*) [CommRing R] {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A]
  (I : Ideal A) (i : ℕ)

/-- Canonical unital ring homomorphism `endSubalgebra R A →+* End_ℤ(localCohomology)`. -/
noncomputable def endSubalgebraRingHom :
    DifferentialOperator.endSubalgebra R A →+*
      Module.End ℤ ((localCohomology I i).obj (ModuleCat.of A A)) :=
  (((canonicalCechLinearEquiv I i (ModuleCat.of A A)).restrictScalars ℤ).symm.conjRingEquiv
    ).toRingHom.comp (cechCohomologyEndRingHom R (idealGenTuple I) i)

/-- Pointwise evaluation of `localCohomology.endSubalgebraRingHom`. -/
@[simp, grind =] theorem endSubalgebraRingHom_apply (P : DifferentialOperator.endSubalgebra R A)
    (z : (localCohomology I i).obj (ModuleCat.of A A)) :
    endSubalgebraRingHom R I i P z =
      (canonicalCechLinearEquiv I i (ModuleCat.of A A)).symm
        (P • canonicalCechLinearEquiv I i (ModuleCat.of A A) z) := by rfl

/-- Canonical unital ring homomorphism `derivationMulSubalgebra R A →+* End_ℤ(localCohomology)`. -/
noncomputable def derivationMulSubalgebraRingHom :
    DifferentialOperator.derivationMulSubalgebra R A →+*
      Module.End ℤ ((localCohomology I i).obj (ModuleCat.of A A)) :=
  (endSubalgebraRingHom R I i).comp
    (Subalgebra.inclusion (DifferentialOperator.derivationMulSubalgebra_le_endSubalgebra R A))

/-- Defining equation for `localCohomology.derivationMulSubalgebraRingHom`. -/
theorem derivationMulSubalgebraRingHom_def :
    derivationMulSubalgebraRingHom R I i =
      (endSubalgebraRingHom R I i).comp (Subalgebra.inclusion
        (DifferentialOperator.derivationMulSubalgebra_le_endSubalgebra R A)) := by rfl

end LocalExplicitR

section LocalImplicitR

variable {R : Type*} [CommRing R] {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A]
  (I : Ideal A) (i : ℕ)

/-- Canonical left `DifferentialOperator.endSubalgebra R A`-module on local cohomology. -/
noncomputable instance instModuleEndSubalgebraObj :
    Module (DifferentialOperator.endSubalgebra R A)
      ((localCohomology I i).obj (ModuleCat.of A A)) :=
  Module.compHom ((localCohomology I i).obj (ModuleCat.of A A)) (endSubalgebraRingHom R I i)

/-- `canonicalCechLinearEquiv` intertwines the `endSubalgebra R A`-actions. -/
@[simp, grind =] theorem canonicalCechLinearEquiv_endSubalgebra_smul
    (P : DifferentialOperator.endSubalgebra R A)
    (z : (localCohomology I i).obj (ModuleCat.of A A)) :
    canonicalCechLinearEquiv I i (ModuleCat.of A A) (P • z) =
      P • canonicalCechLinearEquiv I i (ModuleCat.of A A) z :=
  (canonicalCechLinearEquiv I i (ModuleCat.of A A)).apply_symm_apply _

/-- Compatibility of the `endSubalgebra R A`-action on local cohomology with `A`-scalars. -/
instance instIsCompatibleEndModuleObj :
    DifferentialOperator.IsCompatibleEndModule R A
      ((localCohomology I i).obj (ModuleCat.of A A)) where
  lsmulEndSubalgebraAlgHom_smul' a z := by
    apply (canonicalCechLinearEquiv I i (ModuleCat.of A A)).injective
    rw [canonicalCechLinearEquiv_endSubalgebra_smul,
      DifferentialOperator.lsmulEndSubalgebraAlgHom_smul, map_smul]

/-- Canonical left `DifferentialOperator.derivationMulSubalgebra R A`-module on local cohomology. -/
noncomputable instance instModuleDerivationMulSubalgebraObj :
    Module (DifferentialOperator.derivationMulSubalgebra R A)
      ((localCohomology I i).obj (ModuleCat.of A A)) :=
  Module.compHom ((localCohomology I i).obj (ModuleCat.of A A))
    (derivationMulSubalgebraRingHom R I i)

/-- Inclusion `derivationMulSubalgebra R A ↪ endSubalgebra R A` preserves local cohomology smul. -/
@[simp, grind =] theorem subalgebra_inclusion_smul_obj
    (P : DifferentialOperator.derivationMulSubalgebra R A)
    (z : (localCohomology I i).obj (ModuleCat.of A A)) :
    Subalgebra.inclusion (DifferentialOperator.derivationMulSubalgebra_le_endSubalgebra R A) P •
        z = P • z := by rfl

/-- `canonicalCechLinearEquiv` intertwines the `derivationMulSubalgebra R A`-actions. -/
@[simp, grind =] theorem canonicalCechLinearEquiv_derivationMulSubalgebra_smul
    (P : DifferentialOperator.derivationMulSubalgebra R A)
    (z : (localCohomology I i).obj (ModuleCat.of A A)) :
    canonicalCechLinearEquiv I i (ModuleCat.of A A) (P • z) =
      P • canonicalCechLinearEquiv I i (ModuleCat.of A A) z := by
  rw [← subalgebra_inclusion_smul_obj, canonicalCechLinearEquiv_endSubalgebra_smul,
    subalgebra_inclusion_smul_cechCohomologyObj]

/-- Compatibility of the `derivationMulSubalgebra R A`-action on local cohomology with `A`. -/
instance instIsCompatibleModuleObj :
    DifferentialOperator.IsCompatibleModule R A
      ((localCohomology I i).obj (ModuleCat.of A A)) where
  lsmulAlgHom_smul' a z := by
    rw [← subalgebra_inclusion_smul_obj, subalgebra_inclusion_lsmulAlgHom,
      DifferentialOperator.lsmulEndSubalgebraAlgHom_smul]

section LocalTower

variable [Module R ((localCohomology I i).obj (ModuleCat.of A A))]
  [IsScalarTower R A ((localCohomology I i).obj (ModuleCat.of A A))]

/-- Scalar tower `R → endSubalgebra R A → localCohomology`. -/
instance instIsScalarTowerEndSubalgebraObj :
    IsScalarTower R (DifferentialOperator.endSubalgebra R A)
      ((localCohomology I i).obj (ModuleCat.of A A)) :=
  isScalarTower_endSubalgebra_of_isCompatible R A ((localCohomology I i).obj (ModuleCat.of A A))

/-- Commutativity of `endSubalgebra R A` and `R` scalars on local cohomology. -/
instance instSMulCommClassEndSubalgebraObj :
    SMulCommClass (DifferentialOperator.endSubalgebra R A) R
      ((localCohomology I i).obj (ModuleCat.of A A)) :=
  smulCommClass_endSubalgebra_of_isCompatible R A ((localCohomology I i).obj (ModuleCat.of A A))

/-- Scalar tower `R → derivationMulSubalgebra R A → localCohomology`. -/
instance instIsScalarTowerDerivationMulSubalgebraObj :
    IsScalarTower R (DifferentialOperator.derivationMulSubalgebra R A)
      ((localCohomology I i).obj (ModuleCat.of A A)) :=
  isScalarTower_derivationMulSubalgebra_of_isCompatible R A
    ((localCohomology I i).obj (ModuleCat.of A A))

/-- Commutativity of `derivationMulSubalgebra R A` and `R` scalars on local cohomology. -/
instance instSMulCommClassDerivationMulSubalgebraObj :
    SMulCommClass (DifferentialOperator.derivationMulSubalgebra R A) R
      ((localCohomology I i).obj (ModuleCat.of A A)) :=
  smulCommClass_derivationMulSubalgebra_of_isCompatible R A
    ((localCohomology I i).obj (ModuleCat.of A A))

end LocalTower

end LocalImplicitR

section LocalEndAlgHom

variable (R : Type*) [CommRing R] {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A]
  (I : Ideal A) (i : ℕ)

section WithModuleR

variable [Module R ((localCohomology I i).obj (ModuleCat.of A A))]
  [IsScalarTower R A ((localCohomology I i).obj (ModuleCat.of A A))]

/-- Canonical `R`-algebra homomorphism `endSubalgebra R A →ₐ[R] End_R(localCohomology)`. -/
noncomputable def endSubalgebraAlgHom :
    DifferentialOperator.endSubalgebra R A →ₐ[R]
      Module.End R ((localCohomology I i).obj (ModuleCat.of A A)) :=
  Algebra.lsmul R R ((localCohomology I i).obj (ModuleCat.of A A))

/-- Defining equation for `localCohomology.endSubalgebraAlgHom`. -/
theorem endSubalgebraAlgHom_def :
    endSubalgebraAlgHom R I i =
      Algebra.lsmul R R ((localCohomology I i).obj (ModuleCat.of A A)) := by rfl

/-- Pointwise evaluation of `localCohomology.endSubalgebraAlgHom`. -/
@[simp, grind =] theorem endSubalgebraAlgHom_apply (P : DifferentialOperator.endSubalgebra R A)
    (z : (localCohomology I i).obj (ModuleCat.of A A)) :
    endSubalgebraAlgHom R I i P z = P • z := by rfl

/-- Canonical `R`-algebra homomorphism `derivationMulSubalgebra R A →ₐ[R] End_R(localCohomology)`.
-/
noncomputable def derivationMulSubalgebraAlgHom :
    DifferentialOperator.derivationMulSubalgebra R A →ₐ[R]
      Module.End R ((localCohomology I i).obj (ModuleCat.of A A)) :=
  Algebra.lsmul R R ((localCohomology I i).obj (ModuleCat.of A A))

/-- Defining equation for `localCohomology.derivationMulSubalgebraAlgHom`. -/
theorem derivationMulSubalgebraAlgHom_def :
    derivationMulSubalgebraAlgHom R I i =
      Algebra.lsmul R R ((localCohomology I i).obj (ModuleCat.of A A)) := by rfl

/-- Pointwise evaluation of `localCohomology.derivationMulSubalgebraAlgHom`. -/
@[simp, grind =] theorem derivationMulSubalgebraAlgHom_apply
    (P : DifferentialOperator.derivationMulSubalgebra R A)
    (z : (localCohomology I i).obj (ModuleCat.of A A)) :
    derivationMulSubalgebraAlgHom R I i P z = P • z := by rfl

end WithModuleR

/-- Canonical `R`-algebra homomorphism into `End_R` of scalar-restricted local cohomology. -/
noncomputable def restrictScalarsEndSubalgebraAlgHom :
    DifferentialOperator.endSubalgebra R A →ₐ[R]
      Module.End R ((ModuleCat.restrictScalars (algebraMap R A)).obj
        ((localCohomology I i).obj (ModuleCat.of A A))) :=
  let H := (localCohomology I i).obj (ModuleCat.of A A)
  let _ : Module R H := Module.compHom H (algebraMap R A)
  have : IsScalarTower R A H := IsScalarTower.of_compHom R A H
  endSubalgebraAlgHom R I i

/-- Pointwise evaluation of `localCohomology.restrictScalarsEndSubalgebraAlgHom`. -/
@[simp, grind =] theorem restrictScalarsEndSubalgebraAlgHom_apply
    (P : DifferentialOperator.endSubalgebra R A)
    (z : (ModuleCat.restrictScalars (algebraMap R A)).obj
      ((localCohomology I i).obj (ModuleCat.of A A))) :
    restrictScalarsEndSubalgebraAlgHom R I i P z =
      (P • (show (localCohomology I i).obj (ModuleCat.of A A) from z) :
        (localCohomology I i).obj (ModuleCat.of A A)) := by rfl

/-- Canonical `R`-algebra homomorphism from `derivationMulSubalgebra R A` into `End_R` of
scalar-restricted local cohomology. -/
noncomputable def restrictScalarsDerivationMulSubalgebraAlgHom :
    DifferentialOperator.derivationMulSubalgebra R A →ₐ[R]
      Module.End R ((ModuleCat.restrictScalars (algebraMap R A)).obj
        ((localCohomology I i).obj (ModuleCat.of A A))) :=
  let H := (localCohomology I i).obj (ModuleCat.of A A)
  let _ : Module R H := Module.compHom H (algebraMap R A)
  have : IsScalarTower R A H := IsScalarTower.of_compHom R A H
  derivationMulSubalgebraAlgHom R I i

/-- Pointwise evaluation of `localCohomology.restrictScalarsDerivationMulSubalgebraAlgHom`. -/
@[simp, grind =] theorem restrictScalarsDerivationMulSubalgebraAlgHom_apply
    (P : DifferentialOperator.derivationMulSubalgebra R A)
    (z : (ModuleCat.restrictScalars (algebraMap R A)).obj
      ((localCohomology I i).obj (ModuleCat.of A A))) :
    restrictScalarsDerivationMulSubalgebraAlgHom R I i P z =
      (P • (show (localCohomology I i).obj (ModuleCat.of A A) from z) :
        (localCohomology I i).obj (ModuleCat.of A A)) := by rfl

end LocalEndAlgHom

end LocalCohomologyDifferentialModule

end localCohomology

/-! ### 3. Order-filtration annihilator reduction, faithfulness, and concrete witnesses -/

namespace DifferentialOperator

section AnnihilatorFaithfulness

private lemma exists_subalgebra_lsmul_mem_annihilator_aux {R A M : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {S : Subalgebra R (Module.End R A)} (ι : A →ₐ[R] S)
    (hι : ∀ a : A, (ι a : Module.End R A) = Algebra.lsmul R R A a) [AddCommGroup M] [Module S M] :
    ∀ (m : ℕ) (P : S),
      (P : Module.End R A) ∈ TauCeti.differentialOperators R A A A m →
      P ∈ Module.annihilator S M → P ≠ 0 →
      ∃ g : A, g ≠ 0 ∧ ι g ∈ Module.annihilator S M
  | 0, P, hm, hann, hne => by
    let g : A := (P : Module.End R A) 1
    have hP : P = ι g := Subtype.ext <| LinearMap.ext fun x ↦ by
      rw [hι, Algebra.lsmul_coe, apply_eq_smul_one_of_mem_zero hm]
      exact (smul_eq_mul x g).trans ((mul_comm x g).trans (smul_eq_mul g x).symm)
    refine ⟨g, fun hg ↦ hne ?_, hP ▸ hann⟩
    rw [hP, hg, map_zero]
  | m + 1, P, hm, hann, hne => by
    by_cases hzero : ∀ a : A, TauCeti.smulCommutator R a (P : Module.End R A) = 0
    · exact exists_subalgebra_lsmul_mem_annihilator_aux ι hι 0 P
        (TauCeti.mem_differentialOperators_zero_iff_smulCommutator.mpr hzero) hann hne
    · push Not at hzero
      obtain ⟨a, ha⟩ := hzero
      let Q : S := P * ι a - ι a * P
      have hQ_coe : (Q : Module.End R A) = TauCeti.smulCommutator R a (P : Module.End R A) :=
        LinearMap.ext fun x ↦ by
          dsimp only [Q]
          rw [Subalgebra.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul, LinearMap.sub_apply,
            mul_apply_eq_comp, mul_apply_eq_comp, hι, Algebra.lsmul_coe,
            TauCeti.smulCommutator_apply_apply]
      have hQ_mem : (Q : Module.End R A) ∈ TauCeti.differentialOperators R A A A m :=
        hQ_coe ▸ TauCeti.smulCommutator_mem_differentialOperators hm a
      have hQ_ann : Q ∈ Module.annihilator S M := by
        rw [Module.mem_annihilator] at hann ⊢; intro z; dsimp only [Q]
        rw [sub_smul, mul_smul, mul_smul, hann, hann, smul_zero, sub_self]
      have hQ_ne : Q ≠ 0 := fun h0 ↦ ha (by rw [← hQ_coe, h0, ZeroMemClass.coe_zero])
      exact exists_subalgebra_lsmul_mem_annihilator_aux ι hι m Q hQ_mem hQ_ann hQ_ne

/-- **Order-filtration reduction of `endSubalgebra` annihilators.** -/
theorem exists_lsmulEndSubalgebra_mem_annihilator_of_ne_zero {R A M : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module (endSubalgebra R A) M]
    {P : endSubalgebra R A} (hann : P ∈ Module.annihilator (endSubalgebra R A) M) (hne : P ≠ 0) :
    ∃ g : A, g ≠ 0 ∧
      lsmulEndSubalgebraAlgHom R A g ∈ Module.annihilator (endSubalgebra R A) M := by
  obtain ⟨m, hm⟩ := (mem_endSubalgebra_iff R A).mp P.2
  exact exists_subalgebra_lsmul_mem_annihilator_aux (lsmulEndSubalgebraAlgHom R A)
    (coe_lsmulEndSubalgebraAlgHom_apply) m P hm hann hne

/-- **Order-filtration reduction of `derivationMulSubalgebra` annihilators.** -/
theorem exists_lsmul_mem_annihilator_of_ne_zero {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module (derivationMulSubalgebra R A) M]
    {P : derivationMulSubalgebra R A}
    (hann : P ∈ Module.annihilator (derivationMulSubalgebra R A) M) (hne : P ≠ 0) :
    ∃ g : A, g ≠ 0 ∧ lsmulAlgHom R A g ∈ Module.annihilator (derivationMulSubalgebra R A) M := by
  obtain ⟨m, hm⟩ := (mem_endSubalgebra_iff R A).mp
    (derivationMulSubalgebra_le_endSubalgebra R A P.2)
  exact exists_subalgebra_lsmul_mem_annihilator_aux (lsmulAlgHom R A) (coe_lsmulAlgHom_apply) m P
    hm hann hne

private lemma annihilator_endSubalgebra_eq_bot_of_derivationMulSubalgebra {R A M : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module (endSubalgebra R A) M]
    (h : let _ : Module (derivationMulSubalgebra R A) M :=
           Module.compHom M (Subalgebra.inclusion
             (derivationMulSubalgebra_le_endSubalgebra R A)).toRingHom
         Module.annihilator (derivationMulSubalgebra R A) M = ⊥) :
    Module.annihilator (endSubalgebra R A) M = ⊥ := by
  let _ : Module (derivationMulSubalgebra R A) M :=
    Module.compHom M (Subalgebra.inclusion
      (derivationMulSubalgebra_le_endSubalgebra R A)).toRingHom
  rw [Submodule.eq_bot_iff]; intro P hP; by_contra hne
  obtain ⟨g, hg_ne, hg_ann⟩ := exists_lsmulEndSubalgebra_mem_annihilator_of_ne_zero hP hne
  have hg_der : lsmulAlgHom R A g ∈ Module.annihilator (derivationMulSubalgebra R A) M := by
    rw [Module.mem_annihilator]; intro z
    change Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R A)
      (lsmulAlgHom R A g) • z = 0
    have hinc : Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R A)
        (lsmulAlgHom R A g) = lsmulEndSubalgebraAlgHom R A g :=
      DFunLike.congr_fun (inclusion_comp_lsmulAlgHom R A) g
    rw [hinc]; exact Module.mem_annihilator.mp hg_ann z
  rw [h, Submodule.mem_bot] at hg_der
  have h1 := congrArg (fun f : Module.End R A ↦ f 1) (congrArg Subtype.val hg_der)
  exact hg_ne (by simpa [coe_lsmulAlgHom_apply] using h1)

private lemma lsmulAlgHom_derivation_mem_annihilator {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module (derivationMulSubalgebra R A) M] (D : Derivation R A A)
    {g : A} (hg : lsmulAlgHom R A g ∈ Module.annihilator (derivationMulSubalgebra R A) M) :
    lsmulAlgHom R A (D g) ∈ Module.annihilator (derivationMulSubalgebra R A) M := by
  let δ : derivationMulSubalgebra R A :=
    ⟨(D : Module.End R A), derivation_mem_derivationMulSubalgebra D⟩
  have heq : lsmulAlgHom R A (D g) = δ * lsmulAlgHom R A g - lsmulAlgHom R A g * δ :=
    Subtype.ext <| LinearMap.ext fun x ↦ by
      rw [coe_lsmulAlgHom_apply, Algebra.lsmul_coe, Subalgebra.coe_sub, MulMemClass.coe_mul,
        MulMemClass.coe_mul, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        coe_lsmulAlgHom_apply, Algebra.lsmul_coe]
      change D g * x = D (g * x) - g * D x; rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [heq, Module.mem_annihilator]; rw [Module.mem_annihilator] at hg
  intro z; rw [sub_smul, mul_smul, mul_smul, hg, hg, smul_zero, sub_self]

private lemma not_isUnit_of_lsmulAlgHom_mem_annihilator {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module (derivationMulSubalgebra R A) M] [Nontrivial M] {g : A}
    (hg : lsmulAlgHom R A g ∈ Module.annihilator (derivationMulSubalgebra R A) M) :
    ¬ IsUnit g := by
  rintro ⟨u, rfl⟩; obtain ⟨z, hz⟩ := exists_ne (0 : M)
  have h1 : (1 : derivationMulSubalgebra R A) =
      lsmulAlgHom R A (↑u⁻¹ : A) * lsmulAlgHom R A (u : A) := by
    rw [← map_mul, Units.inv_mul, map_one]
  exact hz (by
    rw [← one_smul (derivationMulSubalgebra R A) z, h1, mul_smul,
      Module.mem_annihilator.mp hg z, smul_zero])

private noncomputable def polyDeriv (K : Type*) [CommRing K] :
    Derivation K (Polynomial K) (Polynomial K) where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by rw [Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul]; ring

private lemma poly_lsmul_annihilator_false {K M : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module (derivationMulSubalgebra K (Polynomial K)) M] [Nontrivial M] :
    ∀ (d : ℕ) (g : Polynomial K), g.natDegree ≤ d → g ≠ 0 →
      lsmulAlgHom K (Polynomial K) g ∈
        Module.annihilator (derivationMulSubalgebra K (Polynomial K)) M → False
  | 0, g, hd, hne, hg => by
    have hdeg : g.natDegree = 0 := Nat.eq_zero_of_le_zero hd
    have hcoeff : g.coeff 0 ≠ 0 := fun hc ↦
      hne (Polynomial.eq_C_of_natDegree_eq_zero hdeg ▸ hc ▸ map_zero Polynomial.C)
    exact not_isUnit_of_lsmulAlgHom_mem_annihilator hg
      (Polynomial.eq_C_of_natDegree_eq_zero hdeg ▸
        (isUnit_iff_ne_zero.mpr hcoeff).map Polynomial.C)
  | d + 1, g, hd, hne, hg => by
    by_cases hle : g.natDegree ≤ d
    · exact poly_lsmul_annihilator_false d g hle hne hg
    · have hdeg : g.natDegree = d + 1 := by omega
      have hlead : g.coeff (d + 1) ≠ 0 := hdeg ▸ Polynomial.leadingCoeff_ne_zero.mpr hne
      have hder_ne : Polynomial.derivative g ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun p : Polynomial K ↦ p.coeff d) h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, mul_eq_zero] at hc
        exact hc.elim hlead (Nat.cast_add_one_ne_zero d)
      have hder_deg : (Polynomial.derivative g).natDegree ≤ d := by
        have := Polynomial.natDegree_derivative_le g; omega
      exact poly_lsmul_annihilator_false d (Polynomial.derivative g) hder_deg hder_ne
        (lsmulAlgHom_derivation_mem_annihilator (polyDeriv K) hg)

/-- Every nontrivial left `derivationMulSubalgebra K K[X]`-module over a characteristic-zero field
`K` has zero annihilator. -/
theorem annihilator_derivationMulSubalgebra_polynomial_eq_bot {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module (derivationMulSubalgebra K (Polynomial K)) M] [Nontrivial M] :
    Module.annihilator (derivationMulSubalgebra K (Polynomial K)) M = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro P hP; by_contra hne
  obtain ⟨g, hg_ne, hg_ann⟩ := exists_lsmul_mem_annihilator_of_ne_zero hP hne
  exact poly_lsmul_annihilator_false g.natDegree g le_rfl hg_ne hg_ann

/-- Every nontrivial left `endSubalgebra K K[X]`-module over a characteristic-zero field `K` has
zero annihilator. -/
theorem annihilator_endSubalgebra_polynomial_eq_bot {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module (endSubalgebra K (Polynomial K)) M] [Nontrivial M] :
    Module.annihilator (endSubalgebra K (Polynomial K)) M = ⊥ :=
  annihilator_endSubalgebra_eq_bot_of_derivationMulSubalgebra <| by
    let _ : Module (derivationMulSubalgebra K (Polynomial K)) M :=
      Module.compHom M (Subalgebra.inclusion
        (derivationMulSubalgebra_le_endSubalgebra K (Polynomial K))).toRingHom
    exact annihilator_derivationMulSubalgebra_polynomial_eq_bot

private lemma mvPowerSeries_lsmul_annihilator_false {K σ M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module (derivationMulSubalgebra K (MvPowerSeries σ K)) M] [Nontrivial M] :
    ∀ (d : ℕ) (g : MvPowerSeries σ K) (β : σ →₀ ℕ),
      β.degree = d → MvPowerSeries.coeff β g ≠ 0 →
      lsmulAlgHom K (MvPowerSeries σ K) g ∈
        Module.annihilator (derivationMulSubalgebra K (MvPowerSeries σ K)) M → False
  | 0, g, β, hdeg, hcoeff, hg => by
    have hβ : β = 0 := by
      by_contra hne; obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hle : β i ≤ β.degree := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum]
        simpa using Finset.single_le_sum (fun j _ ↦ Nat.zero_le (β j * 1)) hi
      have hpos : 0 < β i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      omega
    subst hβ; rw [MvPowerSeries.coeff_zero_eq_constantCoeff] at hcoeff
    exact not_isUnit_of_lsmulAlgHom_mem_annihilator hg
      (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hcoeff))
  | d + 1, g, β, hdeg, hcoeff, hg => by
    classical
    have hβ_ne : β ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hβ_ne
    have hβi : 1 ≤ β i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    let γ : σ →₀ ℕ := β - Finsupp.single i 1
    have hγ_add : γ + Finsupp.single i 1 = β :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hβi)
    have hγ_deg : γ.degree = d := by
      have h1 := map_add Finsupp.degree γ (Finsupp.single i 1)
      rw [hγ_add, hdeg, Finsupp.degree_single] at h1; omega
    have hder_coeff : MvPowerSeries.coeff γ (MvPowerSeries.pderiv i g) ≠ 0 := by
      rw [MvPowerSeries.coeff_pderiv, hγ_add, mul_ne_zero_iff]
      exact ⟨hcoeff, Nat.cast_add_one_ne_zero (γ i)⟩
    exact mvPowerSeries_lsmul_annihilator_false d (MvPowerSeries.pderiv i g) γ hγ_deg hder_coeff
      (lsmulAlgHom_derivation_mem_annihilator (MvPowerSeries.pderiv i) hg)

/-- **Faithfulness over formal power series (`derivationMulSubalgebra`).** -/
theorem annihilator_derivationMulSubalgebra_mvPowerSeries_eq_bot {K σ M : Type*} [Field K]
    [CharZero K] [AddCommGroup M] [Module (derivationMulSubalgebra K (MvPowerSeries σ K)) M]
    [Nontrivial M] :
    Module.annihilator (derivationMulSubalgebra K (MvPowerSeries σ K)) M = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro P hP; by_contra hne
  obtain ⟨g, hg_ne, hg_ann⟩ := exists_lsmul_mem_annihilator_of_ne_zero hP hne
  have hex : ∃ β : σ →₀ ℕ, MvPowerSeries.coeff β g ≠ 0 := by
    by_contra hall; push Not at hall
    exact hg_ne (MvPowerSeries.ext fun β ↦ (hall β).trans (MvPowerSeries.coeff_zero β).symm)
  obtain ⟨β, hβ⟩ := hex
  exact mvPowerSeries_lsmul_annihilator_false β.degree g β rfl hβ hg_ann

/-- **Faithfulness over formal power series (`endSubalgebra`).** -/
theorem annihilator_endSubalgebra_mvPowerSeries_eq_bot {K σ M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module (endSubalgebra K (MvPowerSeries σ K)) M] [Nontrivial M] :
    Module.annihilator (endSubalgebra K (MvPowerSeries σ K)) M = ⊥ :=
  annihilator_endSubalgebra_eq_bot_of_derivationMulSubalgebra <| by
    let _ : Module (derivationMulSubalgebra K (MvPowerSeries σ K)) M :=
      Module.compHom M (Subalgebra.inclusion
        (derivationMulSubalgebra_le_endSubalgebra K (MvPowerSeries σ K))).toRingHom
    exact annihilator_derivationMulSubalgebra_mvPowerSeries_eq_bot

end AnnihilatorFaithfulness

end DifferentialOperator

namespace localCohomology

section LocalCohomologyFaithfulnessAndWitnesses

/-- Over any Noetherian commutative ring `A`, if `g : A` is a non-zero-divisor and not a unit,
then `H^1_{(g)}(A)` is nontrivial. -/
theorem nontrivial_one_span_singleton_of_isSMulRegular {A : Type u} [CommRing A]
    [IsNoetherianRing A] {g : A} (hreg : IsSMulRegular A g) (hnu : ¬ IsUnit g) :
    Nontrivial ((localCohomology (Ideal.span {g}) 1).obj (ModuleCat.of A A)) := by
  have hq : Nontrivial (LocalizedModule (Submonoid.powers g) (ModuleCat.of A A) ⧸
      LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers g) (ModuleCat.of A A))) := by
    refine ⟨⟨0, Submodule.Quotient.mk
      (LocalizedModule.mk (1 : ModuleCat.of A A) ⟨g, Submonoid.mem_powers g⟩), fun h ↦ hnu ?_⟩⟩
    rw [eq_comm, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h
    obtain ⟨a, ha⟩ := h
    rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq] at ha
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := ha; simp only [Submonoid.smul_def, one_smul] at hn
    exact isUnit_iff_exists_inv.mpr ⟨a, (hreg.pow n) (hn : g ^ n * (g * (a : A)) = g ^ n * 1)⟩
  exact (principalOneEquivCokerAwayOfIsNoetherianRing g (ModuleCat.of A A)).toEquiv.nontrivial

/-- Non-degenerate polynomial witness: `H^1_{(X)}(ℚ[X])` is nontrivial. -/
theorem nontrivial_one_span_X_ratPolynomial :
    Nontrivial ((localCohomology (Ideal.span {(Polynomial.X : Polynomial ℚ)}) 1).obj
      (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ))) :=
  nontrivial_one_span_singleton_of_isSMulRegular
    (mul_right_injective₀ Polynomial.X_ne_zero) Polynomial.not_isUnit_X

/-- Faithfulness witness: `H^1_{(X)}(ℚ[X])` has zero `derivationMulSubalgebra`-annihilator. -/
theorem annihilator_derivationMulSubalgebra_one_span_X_ratPolynomial :
    Module.annihilator (DifferentialOperator.derivationMulSubalgebra ℚ (Polynomial ℚ))
      ((localCohomology (Ideal.span {(Polynomial.X : Polynomial ℚ)}) 1).obj
        (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ))) = ⊥ :=
  have := nontrivial_one_span_X_ratPolynomial
  DifferentialOperator.annihilator_derivationMulSubalgebra_polynomial_eq_bot

/-- Faithfulness witness: `H^1_{(X)}(ℚ[X])` has zero `endSubalgebra`-annihilator. -/
theorem annihilator_endSubalgebra_one_span_X_ratPolynomial :
    Module.annihilator (DifferentialOperator.endSubalgebra ℚ (Polynomial ℚ))
      ((localCohomology (Ideal.span {(Polynomial.X : Polynomial ℚ)}) 1).obj
        (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ))) = ⊥ :=
  have := nontrivial_one_span_X_ratPolynomial
  DifferentialOperator.annihilator_endSubalgebra_polynomial_eq_bot

/-- Non-degenerate formal power series witness: `H^1_{(X)}(ℚ⟦X⟧)` is nontrivial. -/
theorem nontrivial_one_span_X_ratPowerSeries :
    Nontrivial ((localCohomology (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) 1).obj
      (ModuleCat.of (PowerSeries ℚ) (PowerSeries ℚ))) :=
  nontrivial_one_span_singleton_of_isSMulRegular (mul_right_injective₀ PowerSeries.X_ne_zero)
    (fun h ↦ by simpa using PowerSeries.isUnit_iff_constantCoeff.mp h)

/-- Faithfulness witness: `H^1_{(X)}(ℚ⟦X⟧)` has zero `derivationMulSubalgebra`-annihilator. -/
theorem annihilator_derivationMulSubalgebra_one_span_X_ratPowerSeries :
    Module.annihilator (DifferentialOperator.derivationMulSubalgebra ℚ (PowerSeries ℚ))
      ((localCohomology (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) 1).obj
        (ModuleCat.of (PowerSeries ℚ) (PowerSeries ℚ))) = ⊥ :=
  have := nontrivial_one_span_X_ratPowerSeries
  DifferentialOperator.annihilator_derivationMulSubalgebra_mvPowerSeries_eq_bot

/-- Faithfulness witness: `H^1_{(X)}(ℚ⟦X⟧)` has zero `endSubalgebra`-annihilator. -/
theorem annihilator_endSubalgebra_one_span_X_ratPowerSeries :
    Module.annihilator (DifferentialOperator.endSubalgebra ℚ (PowerSeries ℚ))
      ((localCohomology (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) 1).obj
        (ModuleCat.of (PowerSeries ℚ) (PowerSeries ℚ))) = ⊥ :=
  have := nontrivial_one_span_X_ratPowerSeries
  DifferentialOperator.annihilator_endSubalgebra_mvPowerSeries_eq_bot

end LocalCohomologyFaithfulnessAndWitnesses

end localCohomology
