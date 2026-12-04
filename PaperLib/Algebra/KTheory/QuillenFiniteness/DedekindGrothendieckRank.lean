module

public import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.Units.Dirichlet
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.RealPlace
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Rational Rank of Lower Algebraic `K`-Groups of Number Rings

For an additive abelian group `A`, its rational rank `rk_ℚ(A)` is the `ℚ`-vector space dimension of
the rationalization `ℚ ⊗[ℤ] A` (`Algebra.KTheory.DedekindRank.rationalRank`). Combining localization
flatness of `ℚ` over `ℤ`, the structure theorem for finitely generated `ℤ`-modules, Minkowski's
finiteness theorem for ideal class groups, Dirichlet's unit theorem, and the stabilized determinant
splitting on `TauCeti.AlgebraicK1`, this module establishes unconditional rank formulas and
finiteness criteria in degrees `0` and `1` for rings of integers `𝓞 K` of algebraic number fields
(Bass 1968; Milnor 1971, §§1–3; Quillen 1973; Borel 1974):

1. **Rationalization, flatness of `ℚ/ℤ`, additivity, and the finiteness criterion**:
   * Exactness of `ℚ ⊗[ℤ] -`, `ker(A → ℚ ⊗[ℤ] A) = Submodule.torsion ℤ A`, and
     `Subsingleton (ℚ ⊗[ℤ] A) ↔ Module.IsTorsion ℤ A`.
   * Additivity of `rationalRank` across products, short exact sequences, and torsion quotients,
     plus `finite_iff_rationalRank_eq_zero`: `Finite A ↔ rationalRank A = 0` for FG groups.
2. **Degree `0` (`K₀(𝓞 K)` and `DedekindK0Model K = ℤ × Additive (ClassGroup (𝓞 K))`)**:
   * Finiteness and rank-`0` vanishing of `ClassGroup (𝓞 K)` and `CommRing.Pic (𝓞 K)`, torsion
     identification `{0} × Cl(𝓞 K)` of order `classNumber K`, `rationalRank = 1`, and generic-rank
     splitting `K₀(𝓞 K) ≃+ ℤ × K̃₀(𝓞 K)`.
3. **Degree `1` (`(𝓞 K)ˣ` and `TauCeti.AlgebraicK1`)**:
   * Unconditional finite generation `Module.Finite ℤ (Additive (𝓞 K)ˣ)`, Dirichlet rational rank
     `rationalRank (Additive (𝓞 K)ˣ) = NumberField.Units.rank K = r₁ + r₂ - 1`, and the exact
     number-field classification `units_finite_iff_finrank_eq_one_or_imaginary_quadratic`:
     `Finite (𝓞 K)ˣ ↔ Module.finrank ℚ K = 1 ∨ (Module.finrank ℚ K = 2 ∧ IsTotallyComplex K)`.
   * Additive determinant splitting `Additive K₁(R) ≃+ Additive Rˣ × Additive SK₁(R)`, rank
     preservation when `SK₁(R)` is torsion, and unconditional `K₁` rank/finiteness over Euclidean
     domains.
4. **Concrete witnesses and sharpness counterexamples**:
   * Explicit rank and cardinality evaluations on `ℚ` / `ℤ`, `GaussianInt`, and `ℚ(√-5)`.
   * Sharpness counterexamples on real quadratic fields (`ℚ(√2)`), dyadic `S`-integers `ℤ[1/2]`
     (`(ℤ[1/2])ˣ ≃* ℤˣ × Multiplicative ℤ`, `rationalRank = 1 ≠ 0`), and non-finitely-generated
     torsion (`ℕ →₀ ZMod 2`).

## Main declarations

* `Algebra.KTheory.DedekindRank.rationalRank`, `Algebra.KTheory.DedekindRank.toRatTensor`,
  `Algebra.KTheory.DedekindRank.ratTensorMap`, `Algebra.KTheory.DedekindRank.ratTensorCongr`
* `Algebra.KTheory.DedekindRank.subsingleton_ratTensor_iff_isTorsion`,
  `Algebra.KTheory.DedekindRank.rationalRank_prod`,
  `Algebra.KTheory.DedekindRank.rationalRank_eq_add_of_shortExact`,
  `Algebra.KTheory.DedekindRank.finite_iff_rationalRank_eq_zero`
* `Algebra.KTheory.DedekindRank.DedekindK0Model`,
  `Algebra.KTheory.DedekindRank.torsionDedekindK0ModelEquiv`,
  `Algebra.KTheory.DedekindRank.rationalRank_dedekindK0Model`,
  `Algebra.KTheory.DedekindRank.exactK0RingOfIntegersSplitEquiv`
* `Algebra.KTheory.DedekindRank.moduleFinite_additive_units`,
  `Algebra.KTheory.DedekindRank.rationalRank_additive_units`,
  `Algebra.KTheory.DedekindRank.units_finite_iff_finrank_eq_one_or_imaginary_quadratic`
* `Algebra.KTheory.DedekindRank.additiveAlgebraicK1DetSplitEquiv`,
  `Algebra.KTheory.DedekindRank.rationalRank_algebraicK1_eq_units_of_isTorsion_specialK1`,
  `Algebra.KTheory.DedekindRank.rationalRank_algebraicK1_of_euclideanDomain`
* `Algebra.KTheory.DedekindRank.dyadicUnitsEquiv`,
  `Algebra.KTheory.DedekindRank.rationalRank_additive_dyadicUnits`,
  `Algebra.KTheory.DedekindRank.sharpness_nonFG_torsion_finsupp_zmodTwo`
-/

public section
noncomputable section

open scoped DirectSum NumberField nonZeroDivisors TensorProduct

namespace PaperLib.Algebra.KTheory.DedekindRank

universe u v w

/-! ### 1. Rationalization `ℚ ⊗[ℤ] A`, flatness of `ℚ/ℤ`, and exact functoriality -/

/-- The **rational rank** `rk_ℚ(A) = dim_ℚ (ℚ ⊗[ℤ] A)` of an additive abelian group `A`, defined as
the `ℚ`-vector space `Module.finrank` of the base-changed tensor product `TensorProduct ℤ ℚ A`. -/
@[expose]
def rationalRank (A : Type*) [AddCommGroup A] : ℕ := Module.finrank ℚ (TensorProduct ℤ ℚ A)

/-- Defining equation for `rationalRank`. -/
theorem rationalRank_def (A : Type*) [AddCommGroup A] :
    rationalRank A = Module.finrank ℚ (TensorProduct ℤ ℚ A) := by rfl

/-- The canonical `ℤ`-linear rationalization homomorphism `a ↦ 1 ⊗ₜ[ℤ] a` from an additive abelian
group `A` into `ℚ ⊗[ℤ] A`. -/
def toRatTensor (A : Type*) [AddCommGroup A] : A →ₗ[ℤ] TensorProduct ℤ ℚ A :=
  TensorProduct.mk ℤ ℚ A 1

@[scoped simp] theorem toRatTensor_apply (A : Type*) [AddCommGroup A] (a : A) :
    toRatTensor A a = (1 : ℚ) ⊗ₜ[ℤ] a := by rfl

/-- If `A` is finitely generated as a `ℤ`-module, then its rationalization `ℚ ⊗[ℤ] A` is a
finite-dimensional `ℚ`-vector space. -/
theorem finite_ratTensor_of_finite_int (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    Module.Finite ℚ (TensorProduct ℤ ℚ A) := by
  have _ : IsLocalizedModule ℤ⁰ (toRatTensor A) :=
    IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  exact Module.Finite.of_isLocalizedModule ℤ⁰ (toRatTensor A)

/-- The field of rational numbers `ℚ` is flat as a `ℤ`-module, being the localization of `ℤ` at its
submonoid `ℤ⁰` of nonzero integers. -/
theorem flat_int_rat : Module.Flat ℤ ℚ := IsLocalization.flat ℚ ℤ⁰

/-- Base change `ℚ ⊗[ℤ] f` of an additive group homomorphism `f : A →+ B`, viewed as a `ℚ`-linear
map `TensorProduct ℤ ℚ A →ₗ[ℚ] TensorProduct ℤ ℚ B`. -/
def ratTensorMap {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : TensorProduct ℤ ℚ A →ₗ[ℚ] TensorProduct ℤ ℚ B :=
  f.toIntLinearMap.baseChange ℚ

@[scoped simp] theorem ratTensorMap_tmul {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (q : ℚ) (a : A) : ratTensorMap f (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] f a := by rfl

/-- Underlying function of `ratTensorMap f` agrees with `f.toIntLinearMap.lTensor ℚ`. -/
theorem coe_ratTensorMap_eq_lTensor {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) :
    (ratTensorMap f : TensorProduct ℤ ℚ A → TensorProduct ℤ ℚ B) = f.toIntLinearMap.lTensor ℚ :=
  LinearMap.baseChange_eq_lTensor (A := ℚ) f.toIntLinearMap

@[scoped simp] theorem ratTensorMap_id (A : Type u) [AddCommGroup A] :
    ratTensorMap (AddMonoidHom.id A) = LinearMap.id := by
  have hid : (AddMonoidHom.id A).toIntLinearMap = LinearMap.id := rfl
  rw [ratTensorMap, hid, LinearMap.baseChange_id]

theorem ratTensorMap_comp {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C) :
    ratTensorMap (g.comp f) = (ratTensorMap g).comp (ratTensorMap f) := by
  have hcomp : (g.comp f).toIntLinearMap = g.toIntLinearMap.comp f.toIntLinearMap := rfl
  rw [ratTensorMap, hcomp, LinearMap.baseChange_comp]
  rfl

@[scoped simp]
theorem ratTensorMap_zero (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] :
    ratTensorMap (0 : A →+ B) = 0 := by
  ext a
  simp

/-- Because `ℚ` is flat over `ℤ`, `ratTensorMap` preserves injectivity of additive homomorphisms. -/
theorem ratTensorMap_injective {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Function.Injective f) :
    Function.Injective (ratTensorMap f) := by
  have _ : Module.Flat ℤ ℚ := flat_int_rat
  rw [coe_ratTensorMap_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap f.toIntLinearMap hf

/-- Right exactness of tensoring with `ℚ`: `ratTensorMap` preserves surjectivity. -/
theorem ratTensorMap_surjective {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Function.Surjective f) :
    Function.Surjective (ratTensorMap f) := by
  rw [coe_ratTensorMap_eq_lTensor]
  exact LinearMap.lTensor_surjective ℚ hf

/-- Because `ℚ` is flat over `ℤ`, `ratTensorMap` preserves exactness of composable additive
homomorphisms `A →+ B →+ C`. -/
theorem ratTensorMap_exact {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (hfg : Function.Exact f g) :
    Function.Exact (ratTensorMap f) (ratTensorMap g) := by
  have _ : Module.Flat ℤ ℚ := flat_int_rat
  have hex : Function.Exact (f.toIntLinearMap.lTensor ℚ) (g.toIntLinearMap.lTensor ℚ) :=
    Module.Flat.lTensor_exact ℚ hfg
  intro y
  rw [coe_ratTensorMap_eq_lTensor, coe_ratTensorMap_eq_lTensor]
  exact hex y

/-- An additive group isomorphism `e : A ≃+ B` induces a `ℚ`-linear equivalence
`ℚ ⊗[ℤ] A ≃ₗ[ℚ] ℚ ⊗[ℤ] B`. -/
def ratTensorCongr {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : TensorProduct ℤ ℚ A ≃ₗ[ℚ] TensorProduct ℤ ℚ B :=
  LinearEquiv.ofLinearMap (ratTensorMap e.toAddMonoidHom) (ratTensorMap e.symm.toAddMonoidHom)
    (by
      have h1 : e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id B :=
        AddMonoidHom.ext e.apply_symm_apply
      rw [← ratTensorMap_comp, h1, ratTensorMap_id])
    (by
      have h2 : e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id A :=
        AddMonoidHom.ext e.symm_apply_apply
      rw [← ratTensorMap_comp, h2, ratTensorMap_id])

@[scoped simp]
theorem ratTensorCongr_tmul {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (q : ℚ) (a : A) :
    ratTensorCongr e (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] e a := by rfl

@[scoped simp]
theorem ratTensorCongr_symm {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : (ratTensorCongr e).symm = ratTensorCongr e.symm := by rfl

/-- Additive group isomorphisms preserve `rationalRank`. -/
theorem rationalRank_congr {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : rationalRank A = rationalRank B := (ratTensorCongr e).finrank_eq

/-- `ℤ`-linear equivalences preserve `rationalRank`. -/
theorem rationalRank_congr_linearEquiv {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃ₗ[ℤ] B) : rationalRank A = rationalRank B := rationalRank_congr e.toAddEquiv

/-- Promotion of an additive equivalence `A ≃+ B` between abelian groups to a `ℤ`-linear
equivalence `A ≃ₗ[ℤ] B`. -/
def addEquivToIntLinearEquiv {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : A ≃ₗ[ℤ] B where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' n a := map_zsmul e n a

/-- Additive isomorphism `Additive (G × H) ≃+ Additive G × Additive H` for multiplicative groups. -/
def additiveProdEquiv (G : Type u) (H : Type v) [MulOneClass G] [MulOneClass H] :
    Additive (G × H) ≃+ Additive G × Additive H where
  toFun p := (Additive.ofMul (Additive.toMul p).1, Additive.ofMul (Additive.toMul p).2)
  invFun q := Additive.ofMul (Additive.toMul q.1, Additive.toMul q.2)
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl

/-! ### 2. Torsion kernel, vanishing on finite groups, products, exact sequences, and free ranks -/

/-- An element `a ∈ A` maps to `0` in `ℚ ⊗[ℤ] A` if and only if `a` belongs to the `ℤ`-torsion
submodule `Submodule.torsion ℤ A`. -/
theorem mem_ker_toRatTensor_iff {A : Type*} [AddCommGroup A] (a : A) :
    a ∈ LinearMap.ker (toRatTensor A) ↔ a ∈ Submodule.torsion ℤ A := by
  have _ : IsLocalizedModule ℤ⁰ (toRatTensor A) :=
    IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  rw [LinearMap.mem_ker, ← map_zero (toRatTensor A), IsLocalizedModule.eq_iff_exists ℤ⁰]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simpa using hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, by simpa using hc⟩⟩

/-- The kernel of `toRatTensor A` equals the `ℤ`-torsion submodule `Submodule.torsion ℤ A`. -/
theorem ker_toRatTensor (A : Type*) [AddCommGroup A] :
    LinearMap.ker (toRatTensor A) = Submodule.torsion ℤ A := by
  ext a
  exact mem_ker_toRatTensor_iff a

/-- Any pure tensor `q ⊗ₜ[ℤ] a` with `a ∈ Submodule.torsion ℤ A` vanishes in `ℚ ⊗[ℤ] A`. -/
theorem tmul_eq_zero_of_mem_torsion {A : Type*} [AddCommGroup A] (q : ℚ) {a : A}
    (ha : a ∈ Submodule.torsion ℤ A) :
    (q ⊗ₜ[ℤ] a : TensorProduct ℤ ℚ A) = 0 := by
  obtain ⟨c, hc⟩ := ha
  have hc0 : ((c : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp c.2)
  have hq : q = (c : ℤ) • (q / (c : ℤ)) := by
    rw [zsmul_eq_mul, mul_div_cancel₀ q hc0]
  rw [hq, TensorProduct.smul_tmul, Submonoid.smul_def] at *
  rw [hc, TensorProduct.tmul_zero]

/-- The rationalization `ℚ ⊗[ℤ] A` is a subsingleton if and only if `A` is a `ℤ`-torsion group. -/
theorem subsingleton_ratTensor_iff_isTorsion (A : Type*) [AddCommGroup A] :
    Subsingleton (TensorProduct ℤ ℚ A) ↔ Module.IsTorsion ℤ A := by
  constructor
  · intro _ a
    have h0 : toRatTensor A a = 0 := Subsingleton.elim _ _
    exact (mem_ker_toRatTensor_iff a).mp h0
  · intro htor
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    refine TensorProduct.inductionOn x (fun q a ↦ ?_) (fun u v hu hv ↦ ?_)
    · exact tmul_eq_zero_of_mem_torsion q (@htor a)
    · rw [hu, hv, add_zero]

/-- Every `ℤ`-torsion abelian group has `rationalRank = 0`. -/
theorem rationalRank_eq_zero_of_isTorsion {A : Type*} [AddCommGroup A]
    (hA : Module.IsTorsion ℤ A) : rationalRank A = 0 := by
  have _ : Subsingleton (TensorProduct ℤ ℚ A) :=
    (subsingleton_ratTensor_iff_isTorsion A).mpr hA
  exact Module.finrank_zero_of_subsingleton

/-- Every finite additive abelian group is a `ℤ`-torsion module. -/
theorem isTorsion_of_finite (A : Type*) [AddCommGroup A] [Finite A] :
    Module.IsTorsion ℤ A := by
  intro a
  have hfin : IsOfFinAddOrder a := isOfFinAddOrder_of_finite a
  have hpos : 0 < addOrderOf a := hfin.addOrderOf_pos
  refine ⟨⟨(addOrderOf a : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hpos.ne')⟩,
    ?_⟩
  change (addOrderOf a : ℤ) • a = 0
  rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]

/-- Every finite additive abelian group is finitely generated as a `ℤ`-module. -/
theorem moduleFinite_int_of_finite (A : Type*) [AddCommGroup A] [Finite A] : Module.Finite ℤ A :=
  ⟨⟨(Set.toFinite (Set.univ : Set A)).toFinset,
    by rw [Set.Finite.coe_toFinset, Submodule.span_univ]⟩⟩

/-- If `A` is a finite additive abelian group, then `ℚ ⊗[ℤ] A` is a subsingleton. -/
theorem subsingleton_ratTensor_of_finite (A : Type*) [AddCommGroup A] [Finite A] :
    Subsingleton (TensorProduct ℤ ℚ A) :=
  (subsingleton_ratTensor_iff_isTorsion A).mpr (isTorsion_of_finite A)

/-- Every finite additive abelian group has `rationalRank = 0`. -/
theorem rationalRank_eq_zero_of_finite (A : Type*) [AddCommGroup A] [Finite A] :
    rationalRank A = 0 := rationalRank_eq_zero_of_isTorsion (isTorsion_of_finite A)

@[scoped simp] theorem rationalRank_of_subsingleton (A : Type*) [AddCommGroup A] [Subsingleton A] :
    rationalRank A = 0 := rationalRank_eq_zero_of_finite A

/-- Rationalization distributes over binary products of additive abelian groups as a `ℚ`-linear
equivalence `ℚ ⊗[ℤ] (A × B) ≃ₗ[ℚ] (ℚ ⊗[ℤ] A) × (ℚ ⊗[ℤ] B)`. -/
def ratTensorProdEquiv (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] :
    TensorProduct ℤ ℚ (A × B) ≃ₗ[ℚ] TensorProduct ℤ ℚ A × TensorProduct ℤ ℚ B :=
  TensorProduct.prodRight ℤ ℚ ℚ A B

@[scoped simp]
theorem ratTensorProdEquiv_tmul (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B]
    (q : ℚ) (p : A × B) :
    ratTensorProdEquiv A B (q ⊗ₜ[ℤ] p) = (q ⊗ₜ[ℤ] p.1, q ⊗ₜ[ℤ] p.2) := by rfl

/-- Crossing any additive abelian group `A` with a `ℤ`-torsion group `B` leaves `rationalRank`
unchanged, with no finite-generation assumption on `A`. -/
theorem rationalRank_prod_of_isTorsion_right (A : Type u) {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (hB : Module.IsTorsion ℤ B) :
    rationalRank (A × B) = rationalRank A := by
  have _ : Subsingleton (TensorProduct ℤ ℚ B) := (subsingleton_ratTensor_iff_isTorsion B).mpr hB
  let _ : Unique (TensorProduct ℤ ℚ B) := ⟨⟨0⟩, fun x ↦ Subsingleton.elim x 0⟩
  exact ((ratTensorProdEquiv A B).trans LinearEquiv.prodUnique).finrank_eq

/-- Crossing a `ℤ`-torsion group `A` on the left with any additive abelian group `B` leaves
`rationalRank` unchanged. -/
theorem rationalRank_prod_of_isTorsion_left {A : Type u} (B : Type v)
    [AddCommGroup A] [AddCommGroup B] (hA : Module.IsTorsion ℤ A) :
    rationalRank (A × B) = rationalRank B := by
  rw [rationalRank_congr AddEquiv.prodComm]
  exact rationalRank_prod_of_isTorsion_right B hA

/-- Crossing any additive abelian group `A` with a finite group `B` preserves `rationalRank`. -/
theorem rationalRank_prod_of_finite_right (A : Type u) (B : Type v)
    [AddCommGroup A] [AddCommGroup B] [Finite B] : rationalRank (A × B) = rationalRank A :=
  rationalRank_prod_of_isTorsion_right A (isTorsion_of_finite B)

/-- Crossing a finite additive abelian group `A` with any group `B` preserves `rationalRank`. -/
theorem rationalRank_prod_of_finite_left (A : Type u) (B : Type v)
    [AddCommGroup A] [AddCommGroup B] [Finite A] : rationalRank (A × B) = rationalRank B :=
  rationalRank_prod_of_isTorsion_left B (isTorsion_of_finite A)

/-- Additivity of `rationalRank` across direct products of finitely generated abelian groups:
`rk_ℚ(A × B) = rk_ℚ(A) + rk_ℚ(B)`. -/
theorem rationalRank_prod (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] [Module.Finite ℤ B] :
    rationalRank (A × B) = rationalRank A + rationalRank B := by
  have _ : Module.Finite ℚ (TensorProduct ℤ ℚ A) := finite_ratTensor_of_finite_int A
  have _ : Module.Finite ℚ (TensorProduct ℤ ℚ B) := finite_ratTensor_of_finite_int B
  rw [rationalRank_def, rationalRank_def, rationalRank_def, (ratTensorProdEquiv A B).finrank_eq,
    Module.finrank_prod]

/-- If `A →+ B →+ C` is exact with `g : B →+ C` surjective and `A` torsion, then `ratTensorMap g`
is a `ℚ`-linear isomorphism `ℚ ⊗[ℤ] B ≃ₗ[ℚ] ℚ ⊗[ℤ] C`. -/
def ratTensorEquivOfExactTorsion {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (hexact : Function.Exact f g) (hsurj : Function.Surjective g)
    (hA : Module.IsTorsion ℤ A) :
    TensorProduct ℤ ℚ B ≃ₗ[ℚ] TensorProduct ℤ ℚ C := by
  refine LinearEquiv.ofBijective (ratTensorMap g) ⟨?_, ratTensorMap_surjective hsurj⟩
  rw [← LinearMap.ker_eq_bot]
  have _ : Subsingleton (TensorProduct ℤ ℚ A) :=
    (subsingleton_ratTensor_iff_isTorsion A).mpr hA
  have hex : Function.Exact (ratTensorMap f) (ratTensorMap g) := ratTensorMap_exact hexact
  rw [LinearMap.exact_iff.mp hex, eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x 0, map_zero]
  exact Submodule.zero_mem ⊥

/-- In any exact sequence `A →+ B →+ C → 0` with `A` a `ℤ`-torsion group, `rationalRank B =
rationalRank C` with no finite-generation assumption on `B` or `C`. -/
theorem rationalRank_eq_of_exact_of_isTorsion {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (hexact : Function.Exact f g) (hsurj : Function.Surjective g)
    (hA : Module.IsTorsion ℤ A) :
    rationalRank B = rationalRank C :=
  (ratTensorEquivOfExactTorsion hexact hsurj hA).finrank_eq

/-- Quotienting an abelian group `A` by any `ℤ`-torsion subgroup `H` preserves `rationalRank`. -/
theorem rationalRank_quotient_of_isTorsion {A : Type u} [AddCommGroup A] (H : AddSubgroup A)
    (hH : Module.IsTorsion ℤ H) : rationalRank (A ⧸ H) = rationalRank A := by
  symm
  refine rationalRank_eq_of_exact_of_isTorsion (f := H.subtype) (g := QuotientAddGroup.mk' H)
    ?_ (QuotientAddGroup.mk'_surjective H) hH
  intro x
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, Set.mem_range, Subtype.exists]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩

/-- Quotienting any abelian group `A` by its torsion subgroup preserves `rationalRank`. -/
@[scoped simp]
theorem rationalRank_quotient_torsion (A : Type u) [AddCommGroup A] :
    rationalRank (A ⧸ (Submodule.torsion ℤ A).toAddSubgroup) = rationalRank A :=
  rationalRank_quotient_of_isTorsion _ fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩

/-- Additivity of `rationalRank` across any short exact sequence `0 → A → B → C → 0` of abelian
groups with `B` finitely generated over `ℤ`: `rk_ℚ(B) = rk_ℚ(A) + rk_ℚ(C)`. -/
theorem rationalRank_eq_add_of_shortExact {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module.Finite ℤ B]
    {f : A →+ B} {g : B →+ C} (hinj : Function.Injective f) (hexact : Function.Exact f g)
    (hsurj : Function.Surjective g) :
    rationalRank B = rationalRank A + rationalRank C := by
  have _ : FiniteDimensional ℚ (TensorProduct ℤ ℚ B) := finite_ratTensor_of_finite_int B
  have hinjQ : Function.Injective (ratTensorMap f) := ratTensorMap_injective hinj
  have hsurjQ : Function.Surjective (ratTensorMap g) := ratTensorMap_surjective hsurj
  have hexQ : Function.Exact (ratTensorMap f) (ratTensorMap g) := ratTensorMap_exact hexact
  have hnull := LinearMap.finrank_range_add_finrank_ker (ratTensorMap g)
  have hrg : Module.finrank ℚ (LinearMap.range (ratTensorMap g)) = rationalRank C := by
    rw [LinearMap.range_eq_top.mpr hsurjQ]
    exact finrank_top ℚ (TensorProduct ℤ ℚ C)
  have hkg : Module.finrank ℚ (LinearMap.ker (ratTensorMap g)) = rationalRank A := by
    rw [LinearMap.exact_iff.mp hexQ]
    exact (LinearEquiv.ofInjective (ratTensorMap f) hinjQ).symm.finrank_eq
  rw [rationalRank_def B, ← hnull, hrg, hkg, add_comm]

/-- Canonical `ℚ`-linear isomorphism `ℚ ⊗[ℤ] ℤ ≃ₗ[ℚ] ℚ` sending `q ⊗ₜ n` to `n • q`. -/
def ratTensorIntEquiv : TensorProduct ℤ ℚ ℤ ≃ₗ[ℚ] ℚ :=
  (Algebra.TensorProduct.rid ℤ ℚ ℚ).toLinearEquiv

@[scoped simp]
theorem rationalRank_int : rationalRank ℤ = 1 := by
  rw [rationalRank_def, ratTensorIntEquiv.finrank_eq, Module.finrank_self]

/-- The rational rank of `Fin r → ℤ` equals `r`. -/
theorem rationalRank_fin_pi_int (r : ℕ) : rationalRank (Fin r → ℤ) = r := by
  induction r with
  | zero => exact rationalRank_of_subsingleton (Fin 0 → ℤ)
  | succ r ih =>
    let e : (Fin (r + 1) → ℤ) ≃+ ℤ × (Fin r → ℤ) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        map_add' := fun _ _ ↦ rfl }
    rw [rationalRank_congr e, rationalRank_prod, rationalRank_int, ih, add_comm]

/-- The rational rank of a finite product `ι → ℤ` of copies of `ℤ` equals `Fintype.card ι`. -/
@[scoped simp]
theorem rationalRank_pi_int (ι : Type*) [Fintype ι] :
    rationalRank (ι → ℤ) = Fintype.card ι := by
  let σ := Fintype.equivFin ι
  let e : (ι → ℤ) ≃+ (Fin (Fintype.card ι) → ℤ) :=
    { toFun := fun f k ↦ f (σ.symm k)
      invFun := fun g i ↦ g (σ i)
      left_inv := fun f ↦ funext fun i ↦ congrArg f (σ.symm_apply_apply i)
      right_inv := fun g ↦ funext fun k ↦ congrArg g (σ.apply_symm_apply k)
      map_add' := fun _ _ ↦ rfl }
  rw [rationalRank_congr e, rationalRank_fin_pi_int]

@[scoped simp]
theorem rationalRank_finsupp_int (r : ℕ) : rationalRank (Fin r →₀ ℤ) = r := by
  rw [rationalRank_congr_linearEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)),
    rationalRank_fin_pi_int]

/-- Any free `ℤ`-module with a `Fintype`-indexed `ℤ`-basis `b : Module.Basis ι ℤ A` has
`rationalRank A = Fintype.card ι`. -/
theorem rationalRank_of_basis_int {A : Type u} {ι : Type v} [AddCommGroup A] [Fintype ι]
    (b : Module.Basis ι ℤ A) : rationalRank A = Fintype.card ι := by
  rw [rationalRank_congr_linearEquiv b.equivFun, rationalRank_pi_int]

/-! ### 3. Structure theorem and fundamental finiteness criterion for FG abelian groups -/

private lemma finite_directSum_quotient_span_irreducible {ι : Type} [Finite ι] (p : ι → ℤ)
    (hp : ∀ i, Irreducible (p i)) (e : ι → ℕ) :
    Finite (⨁ i : ι, ℤ ⧸ (Submodule.span ℤ {p i ^ e i} : Submodule ℤ ℤ)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : ∀ i : ι, NeZero (p i ^ e i).natAbs := fun i ↦
    ⟨Int.natAbs_ne_zero.mpr (pow_ne_zero (e i) (hp i).ne_zero)⟩
  have _ : ∀ i : ι, Finite (ℤ ⧸ (Submodule.span ℤ {p i ^ e i} : Submodule ℤ ℤ)) := fun i ↦
    Finite.of_equiv _ (p i ^ e i).quotientSpanEquivZMod.symm.toEquiv
  exact Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm

/-- Structure decomposition with rational rank: every finitely generated abelian group `A` splits
as `(Fin (rationalRank A) → ℤ) × T` for a finite abelian group `T`. -/
theorem exists_free_prod_finite_and_rationalRank (A : Type u) [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T),
      Nonempty (A ≃+ (Fin (rationalRank A) → ℤ) × T) := by
  obtain ⟨n, ι, hι, p, hp, e, ⟨l⟩⟩ := Module.equiv_free_prod_directSum ℤ A
  let T : Type := ⨁ i : ι, ℤ ⧸ (Submodule.span ℤ {p i ^ e i} : Submodule ℤ ℤ)
  have _ : Finite ι := hι.finite
  have hfinT : Finite T := finite_directSum_quotient_span_irreducible p hp e
  let eFree : (Fin n →₀ ℤ) ≃+ (Fin n → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv
  let eA : A ≃+ (Fin n → ℤ) × T := l.toAddEquiv.trans (eFree.prodCongr (AddEquiv.refl T))
  have hrk : rationalRank A = n := by
    rw [rationalRank_congr eA, rationalRank_prod_of_finite_right, rationalRank_fin_pi_int]
  subst hrk
  exact ⟨T, inferInstance, hfinT, ⟨eA⟩⟩

/-- **Fundamental Finiteness Criterion for Finitely Generated Abelian Groups**: a finitely
generated additive abelian group `A` is `Finite` if and only if `rationalRank A = 0`. -/
theorem finite_iff_rationalRank_eq_zero (A : Type u) [AddCommGroup A] [Module.Finite ℤ A] :
    Finite A ↔ rationalRank A = 0 := by
  refine ⟨fun _ ↦ rationalRank_eq_zero_of_finite A, fun hrk ↦ ?_⟩
  obtain ⟨T, _, _, ⟨eA⟩⟩ := exists_free_prod_finite_and_rationalRank A
  rw [hrk] at eA
  exact Finite.of_equiv ((Fin 0 → ℤ) × T) eA.symm.toEquiv

/-- For a finitely generated abelian group `A`, `Module.IsTorsion ℤ A ↔ rationalRank A = 0`. -/
theorem isTorsion_iff_rationalRank_eq_zero (A : Type u) [AddCommGroup A] [Module.Finite ℤ A] :
    Module.IsTorsion ℤ A ↔ rationalRank A = 0 :=
  ⟨rationalRank_eq_zero_of_isTorsion, fun hrk ↦
    @isTorsion_of_finite A _ ((finite_iff_rationalRank_eq_zero A).mpr hrk)⟩

/-- A finitely generated abelian group `A` is `Infinite` if and only if `0 < rationalRank A`. -/
theorem infinite_iff_rationalRank_pos (A : Type u) [AddCommGroup A] [Module.Finite ℤ A] :
    Infinite A ↔ 0 < rationalRank A := by
  rw [← not_finite_iff_infinite, finite_iff_rationalRank_eq_zero, Nat.pos_iff_ne_zero]

/-- For every finitely generated abelian group `A`, `Submodule.torsion ℤ A` is finite. -/
theorem finite_torsion_of_moduleFinite (A : Type u) [AddCommGroup A] [Module.Finite ℤ A] :
    Finite (Submodule.torsion ℤ A) := by
  have _ : Module.Finite ℤ (Submodule.torsion ℤ A) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (Submodule.torsion ℤ A))
  exact (finite_iff_rationalRank_eq_zero (Submodule.torsion ℤ A)).mpr
    (rationalRank_eq_zero_of_isTorsion fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩)

/-! ### 4. Degree `0`: ideal class finiteness, `DedekindK0Model`, and generic-rank splitting -/

section DegreeZero

/-- By Minkowski's geometry-of-numbers bound, the additive ideal class group
`Additive (ClassGroup (𝓞 K))` of a number field `K` is finite. -/
private theorem finite_additive_classGroup (K : Type*) [Field K] [NumberField K] :
    Finite (Additive (ClassGroup (𝓞 K))) := Finite.of_equiv (ClassGroup (𝓞 K)) Additive.ofMul

/-- The cardinality of `Additive (ClassGroup (𝓞 K))` equals `NumberField.classNumber K`. -/
theorem natCard_additive_classGroup (K : Type*) [Field K] [NumberField K] :
    Nat.card (Additive (ClassGroup (𝓞 K))) = NumberField.classNumber K := by
  rw [Nat.card_congr Additive.ofMul.symm, Nat.card_eq_fintype_card]
  rfl

/-- `Additive (ClassGroup (𝓞 K))` is finitely generated over `ℤ`. -/
theorem moduleFinite_additive_classGroup (K : Type*) [Field K] [NumberField K] :
    Module.Finite ℤ (Additive (ClassGroup (𝓞 K))) :=
  have _ : Finite (Additive (ClassGroup (𝓞 K))) := finite_additive_classGroup K
  moduleFinite_int_of_finite _

/-- `Additive (ClassGroup (𝓞 K))` is a `ℤ`-torsion group. -/
theorem isTorsion_additive_classGroup (K : Type*) [Field K] [NumberField K] :
    Module.IsTorsion ℤ (Additive (ClassGroup (𝓞 K))) :=
  have _ : Finite (Additive (ClassGroup (𝓞 K))) := finite_additive_classGroup K
  isTorsion_of_finite _

/-- Rationalization kills the ideal class group of a number field:
`Subsingleton (ℚ ⊗[ℤ] Additive (ClassGroup (𝓞 K)))`. -/
theorem subsingleton_ratTensor_additive_classGroup (K : Type*) [Field K] [NumberField K] :
    Subsingleton (TensorProduct ℤ ℚ (Additive (ClassGroup (𝓞 K)))) :=
  (subsingleton_ratTensor_iff_isTorsion _).mpr (isTorsion_additive_classGroup K)

/-- The ideal class group of any number field has vanishing rational rank. -/
@[scoped simp] theorem rationalRank_additive_classGroup (K : Type*) [Field K] [NumberField K] :
    rationalRank (Additive (ClassGroup (𝓞 K))) = 0 :=
  rationalRank_eq_zero_of_isTorsion (isTorsion_additive_classGroup K)

/-- Canonical additive isomorphism between the Picard group `CommRing.Pic (𝓞 K)` and the ideal
class group `ClassGroup (𝓞 K)` of the ring of integers. -/
def additivePicEquivClassGroup (K : Type*) [Field K] :
    Additive (CommRing.Pic (𝓞 K)) ≃+ Additive (ClassGroup (𝓞 K)) :=
  MulEquiv.toAdditive (ClassGroup.equivPic (𝓞 K)).symm

/-- For every number field `K`, `Additive (CommRing.Pic (𝓞 K))` is finite of rank `0`. -/
theorem finite_and_rationalRank_pic_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    Finite (Additive (CommRing.Pic (𝓞 K))) ∧
      Nat.card (Additive (CommRing.Pic (𝓞 K))) = NumberField.classNumber K ∧
      rationalRank (Additive (CommRing.Pic (𝓞 K))) = 0 := by
  have _ : Finite (Additive (ClassGroup (𝓞 K))) := finite_additive_classGroup K
  refine ⟨Finite.of_equiv _ (additivePicEquivClassGroup K).symm.toEquiv, ?_, ?_⟩
  · rw [Nat.card_congr (additivePicEquivClassGroup K).toEquiv, natCard_additive_classGroup]
  · rw [rationalRank_congr (additivePicEquivClassGroup K), rationalRank_additive_classGroup]

/-- The **Steinitz rank-determinant model** `ℤ × Additive (ClassGroup (𝓞 K))` of the Grothendieck
group `K₀(𝓞 K)` of a Dedekind number ring `𝓞 K`, recording `(rk_{𝓞 K}(P), [det(P)])`. -/
abbrev DedekindK0Model (K : Type*) [Field K] : Type _ := ℤ × Additive (ClassGroup (𝓞 K))

/-- Projective rank projection `DedekindK0Model K →+ ℤ`. -/
def dedekindK0RankHom (K : Type*) [Field K] : DedekindK0Model K →+ ℤ :=
  AddMonoidHom.fst ℤ (Additive (ClassGroup (𝓞 K)))

/-- Steinitz determinant-class projection `DedekindK0Model K →+ Additive (ClassGroup (𝓞 K))`. -/
def dedekindK0ClassHom (K : Type*) [Field K] :
    DedekindK0Model K →+ Additive (ClassGroup (𝓞 K)) :=
  AddMonoidHom.snd ℤ (Additive (ClassGroup (𝓞 K)))

/-- Free-module rank section `ℤ →+ DedekindK0Model K` sending `n` to `(n, 0)`. -/
def dedekindK0FreeSection (K : Type*) [Field K] : ℤ →+ DedekindK0Model K :=
  AddMonoidHom.inl ℤ (Additive (ClassGroup (𝓞 K)))

/-- Ideal-class inclusion `Additive (ClassGroup (𝓞 K)) →+ DedekindK0Model K` sending `c` to
`(0, c)`. -/
def dedekindK0ClassInclusion (K : Type*) [Field K] :
    Additive (ClassGroup (𝓞 K)) →+ DedekindK0Model K :=
  AddMonoidHom.inr ℤ (Additive (ClassGroup (𝓞 K)))

@[scoped simp] theorem dedekindK0RankHom_comp_freeSection (K : Type*) [Field K] :
    (dedekindK0RankHom K).comp (dedekindK0FreeSection K) = AddMonoidHom.id ℤ := by
  ext
  rfl

/-- Exactness of the Steinitz sequence
`0 → Additive (ClassGroup (𝓞 K)) → DedekindK0Model K → ℤ → 0`. -/
theorem exact_dedekindK0ClassInclusion_rankHom (K : Type*) [Field K] :
    Function.Injective (dedekindK0ClassInclusion K) ∧
      Function.Exact (dedekindK0ClassInclusion K) (dedekindK0RankHom K) ∧
      Function.Surjective (dedekindK0RankHom K) :=
  ⟨fun _ _ h ↦ congrArg Prod.snd h,
    fun p ↦ ⟨fun hp ↦ ⟨p.2, Prod.ext hp.symm rfl⟩, fun ⟨_, hc⟩ ↦ hc ▸ rfl⟩,
    fun n ↦ ⟨(n, 0), rfl⟩⟩

/-- Quotienting `DedekindK0Model K` by the free-module subgroup `im(dedekindK0FreeSection K)`
recovers `Additive (ClassGroup (𝓞 K))`. -/
def dedekindK0QuotientFreeEquivClassGroup (K : Type*) [Field K] :
    (DedekindK0Model K ⧸ (dedekindK0FreeSection K).range) ≃+ Additive (ClassGroup (𝓞 K)) :=
  AddMonoidHom.toAddEquiv
    (QuotientAddGroup.lift (dedekindK0FreeSection K).range (dedekindK0ClassHom K) <| by
      rintro _ ⟨_, rfl⟩
      rfl)
    ((QuotientAddGroup.mk' (dedekindK0FreeSection K).range).comp (dedekindK0ClassInclusion K))
    (AddMonoidHom.ext fun q ↦ by
      induction q using QuotientAddGroup.induction_on with | H p =>
      rcases p with ⟨n, c⟩
      change QuotientAddGroup.mk ((0 : ℤ), c) = QuotientAddGroup.mk (n, c)
      rw [QuotientAddGroup.eq]
      exact ⟨n, Prod.ext (by simp [dedekindK0FreeSection]) (by simp [dedekindK0FreeSection])⟩)
    (AddMonoidHom.ext fun _ ↦ rfl)

/-- For every number field `K`, `DedekindK0Model K` is a finitely generated `ℤ`-module. -/
theorem moduleFinite_dedekindK0Model (K : Type*) [Field K] [NumberField K] :
    Module.Finite ℤ (DedekindK0Model K) := by
  have _ : Module.Finite ℤ (Additive (ClassGroup (𝓞 K))) := moduleFinite_additive_classGroup K
  exact Module.Finite.prod

/-- An element `(n, c) ∈ DedekindK0Model K` is `ℤ`-torsion if and only if its rank `n` vanishes. -/
theorem mem_torsion_dedekindK0Model_iff (K : Type*) [Field K] [NumberField K]
    (x : DedekindK0Model K) :
    x ∈ Submodule.torsion ℤ (DedekindK0Model K) ↔ x.1 = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    have hm1 : (m : ℤ) * x.1 = 0 := congrArg Prod.fst hm
    exact (mul_eq_zero.mp hm1).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp m.2)
  · intro hx1
    obtain ⟨m, hm⟩ := @isTorsion_additive_classGroup K _ _ x.2
    refine ⟨m, Prod.ext ?_ hm⟩
    change (m : ℤ) * x.1 = 0
    rw [hx1, mul_zero]

/-- The torsion subgroup of `DedekindK0Model K` equals `{0} × Additive (ClassGroup (𝓞 K))`, the
image of `dedekindK0ClassInclusion K`. -/
theorem torsion_dedekindK0Model_eq_range (K : Type*) [Field K] [NumberField K] :
    (Submodule.torsion ℤ (DedekindK0Model K)).toAddSubgroup =
      (dedekindK0ClassInclusion K).range := by
  ext x
  change x ∈ Submodule.torsion ℤ (DedekindK0Model K) ↔ x ∈ (dedekindK0ClassInclusion K).range
  rw [mem_torsion_dedekindK0Model_iff]
  refine ⟨fun hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rfl

/-- Canonical additive isomorphism identifying the torsion submodule of `DedekindK0Model K` with
`Additive (ClassGroup (𝓞 K))`. -/
def torsionDedekindK0ModelEquiv (K : Type*) [Field K] [NumberField K] :
    Submodule.torsion ℤ (DedekindK0Model K) ≃+ Additive (ClassGroup (𝓞 K)) where
  toFun x := x.1.2
  invFun c := ⟨(0, c), (mem_torsion_dedekindK0Model_iff K (0, c)).mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext ((mem_torsion_dedekindK0Model_iff K x.1).mp x.2).symm rfl)
  right_inv _ := by rfl
  map_add' _ _ := by rfl

/-- The torsion submodule of `DedekindK0Model K` is finite of order `NumberField.classNumber K`. -/
theorem natCard_torsion_dedekindK0Model (K : Type*) [Field K] [NumberField K] :
    Finite (Submodule.torsion ℤ (DedekindK0Model K)) ∧
      Nat.card (Submodule.torsion ℤ (DedekindK0Model K)) = NumberField.classNumber K := by
  have _ : Finite (Additive (ClassGroup (𝓞 K))) := finite_additive_classGroup K
  refine ⟨Finite.of_equiv _ (torsionDedekindK0ModelEquiv K).symm.toEquiv, ?_⟩
  rw [Nat.card_congr (torsionDedekindK0ModelEquiv K).toEquiv, natCard_additive_classGroup]

/-- **Degree `0` Grothendieck Rank Theorem**: for every number field `K`, `DedekindK0Model K` has
exact rational rank `1` (and is therefore infinite). -/
theorem rationalRank_dedekindK0Model (K : Type*) [Field K] [NumberField K] :
    rationalRank (DedekindK0Model K) = 1 := by
  have _ : Finite (Additive (ClassGroup (𝓞 K))) := finite_additive_classGroup K
  rw [rationalRank_prod_of_finite_right, rationalRank_int]

/-- `DedekindK0Model K` is infinite for every number field `K`. -/
theorem infinite_dedekindK0Model (K : Type*) [Field K] [NumberField K] :
    Infinite (DedekindK0Model K) := by
  have _ : Module.Finite ℤ (DedekindK0Model K) := moduleFinite_dedekindK0Model K
  rw [infinite_iff_rationalRank_pos, rationalRank_dedekindK0Model]
  exact Nat.zero_lt_one

/-- Generic projective rank homomorphism `K₀(𝓞 K) →+ ℤ` on `TauCeti.ExactK0` induced by scalar
extension along `algebraMap (𝓞 K) K : 𝓞 K →+* K` followed by `K`-vector space dimension. -/
def genericProjectiveRankHom (K : Type u) [Field K] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (𝓞 K)) →+ ℤ :=
  (TauCeti.projectiveFinrankEquiv K).toAddMonoidHom.comp
    (algebraMap (𝓞 K) K).finiteProjectiveModulesK0Extend

@[scoped simp]
theorem genericProjectiveRankHom_comp_freeClassHom (K : Type u) [Field K] :
    (genericProjectiveRankHom K).comp (TauCeti.freeClassHom (𝓞 K)) = AddMonoidHom.id ℤ := by
  ext
  change TauCeti.projectiveFinrankEquiv K
      ((algebraMap (𝓞 K) K).finiteProjectiveModulesK0Extend (TauCeti.freeClassHom (𝓞 K) 1)) = 1
  rw [RingHom.finiteProjectiveModulesK0Extend_freeClassHom, TauCeti.freeClassHom_one,
    TauCeti.projectiveFinrankEquiv_freeUnitObj]

/-- Over any field `K`, generic rank splits the exact sequence
`0 → ℤ → K₀(𝓞 K) → K̃₀(𝓞 K) → 0` into a canonical direct-sum decomposition
`K₀(𝓞 K) ≃+ ℤ × K̃₀(𝓞 K)` on `TauCeti.ExactK0`. -/
def exactK0RingOfIntegersSplitEquiv (K : Type u) [Field K] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (𝓞 K)) ≃+
      ℤ × TauCeti.ReducedProjectiveK0 (𝓞 K) :=
  let rk := genericProjectiveRankHom K
  let α := TauCeti.freeClassHom (𝓞 K)
  let q := TauCeti.ReducedProjectiveK0.mk (𝓞 K)
  let hrk_α : ∀ n : ℤ, rk (α n) = n :=
    DFunLike.congr_fun (genericProjectiveRankHom_comp_freeClassHom K)
  let σ : TauCeti.ReducedProjectiveK0 (𝓞 K) →+
      TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (𝓞 K)) :=
    TauCeti.ReducedProjectiveK0.lift (AddMonoidHom.id _ - α.comp rk) (by
      change TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj (𝓞 K)) -
          α (rk (TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj (𝓞 K)))) = 0
      rw [← TauCeti.freeClassHom_one, hrk_α 1]
      exact sub_self _)
  AddMonoidHom.toAddEquiv (rk.prod q) (α.coprod σ)
    (AddMonoidHom.ext fun x ↦ by
      change α (rk x) + σ (q x) = x
      have hσ : σ (q x) = x - α (rk x) := TauCeti.ReducedProjectiveK0.lift_mk _ _ x
      rw [hσ, add_sub_cancel])
    (AddMonoidHom.ext fun ⟨m, w⟩ ↦ by
      induction w using TauCeti.ReducedProjectiveK0.induction_on with | mk x =>
      have hσ : σ (q x) = x - α (rk x) := TauCeti.ReducedProjectiveK0.lift_mk _ _ x
      refine Prod.ext ?_ ?_
      · change rk (α m + σ (q x)) = m
        rw [hσ, map_add, map_sub, hrk_α, hrk_α, sub_self, add_zero]
      · change q (α m + σ (q x)) = q x
        rw [hσ, map_add, map_sub, TauCeti.ReducedProjectiveK0.mk_freeClassHom,
          TauCeti.ReducedProjectiveK0.mk_freeClassHom, zero_add, sub_zero])

/-- When `NumberField.classNumber K = 1` (equivalently `IsPrincipalIdealRing (𝓞 K)`), genuine
projective `K₀(𝓞 K)` is canonically isomorphic to `DedekindK0Model K`. -/
def exactK0EquivDedekindK0ModelOfClassNumberOne (K : Type u) [Field K] [NumberField K]
    (hK : NumberField.classNumber K = 1) :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (𝓞 K)) ≃+
      DedekindK0Model K := by
  have _ : IsPrincipalIdealRing (𝓞 K) := NumberField.classNumber_eq_one_iff.mp hK
  have hcard : Nat.card (Additive (ClassGroup (𝓞 K))) = 1 :=
    (natCard_additive_classGroup K).trans hK
  have _ : Subsingleton (Additive (ClassGroup (𝓞 K))) := (Nat.card_eq_one_iff_unique.mp hcard).1
  let _ : Unique (Additive (ClassGroup (𝓞 K))) := ⟨⟨0⟩, fun c ↦ Subsingleton.elim c 0⟩
  exact (TauCeti.projectiveFinrankEquiv (𝓞 K)).trans AddEquiv.prodUnique.symm

/-- When `NumberField.classNumber K = 1`, `TauCeti.ExactK0` of `𝓞 K` has `rationalRank = 1`. -/
theorem rationalRank_exactK0_of_classNumber_eq_one (K : Type u) [Field K] [NumberField K]
    (hK : NumberField.classNumber K = 1) :
    rationalRank
        (TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (𝓞 K))) = 1 :=
  (rationalRank_congr (exactK0EquivDedekindK0ModelOfClassNumberOne K hK)).trans
    (rationalRank_dedekindK0Model K)

end DegreeZero

/-! ### 5. Degree `1` units `(𝓞 K)ˣ`: Dirichlet rank `r₁ + r₂ - 1` and finiteness classification -/

section DegreeOneUnits

/-- The additive torsion unit group `Additive (NumberField.Units.torsion K)` of a number field is
finite of cardinality `NumberField.Units.torsionOrder K` and has `rationalRank = 0`. -/
theorem finite_and_rationalRank_unitsTorsion (K : Type*) [Field K] [NumberField K] :
    Finite (Additive (NumberField.Units.torsion K)) ∧
      Nat.card (Additive (NumberField.Units.torsion K)) = NumberField.Units.torsionOrder K ∧
      rationalRank (Additive (NumberField.Units.torsion K)) = 0 := by
  have _ : Finite (Additive (NumberField.Units.torsion K)) :=
    Finite.of_equiv (NumberField.Units.torsion K) Additive.ofMul
  exact ⟨‹_›, Nat.card_congr Additive.ofMul.symm, rationalRank_eq_zero_of_finite _⟩

/-- Direct computation from `NumberField.Units.basisModTorsion K`: the quotient of `(𝓞 K)ˣ` by its
torsion subgroup has `rationalRank = NumberField.Units.rank K`. -/
theorem rationalRank_unitsModTorsion (K : Type*) [Field K] [NumberField K] :
    rationalRank (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)) = NumberField.Units.rank K :=
  (rationalRank_of_basis_int (NumberField.Units.basisModTorsion K)).trans (Fintype.card_fin _)

/-- Additive form of Dirichlet's unit theorem: `Additive (𝓞 K)ˣ` decomposes as the direct product
of `Additive (NumberField.Units.torsion K)` and `Fin (NumberField.Units.rank K) → ℤ`. -/
def additiveUnitsEquivTorsionProdFree (K : Type*) [Field K] [NumberField K] :
    Additive (𝓞 K)ˣ ≃+
      Additive (NumberField.Units.torsion K) × (Fin (NumberField.Units.rank K) → ℤ) :=
  (MulEquiv.toAdditive (NumberField.unitsMulEquivTorsionProdMultiplicative K)).trans
    ((additiveProdEquiv (NumberField.Units.torsion K)
      (Multiplicative (Fin (NumberField.Units.rank K) → ℤ))).trans
        ((AddEquiv.refl _).prodCongr (AddEquiv.refl _)))

/-- **Dirichlet Finite Generation**: for every number field `K`, `Additive (𝓞 K)ˣ` is a finitely
generated `ℤ`-module. -/
theorem moduleFinite_additive_units (K : Type*) [Field K] [NumberField K] :
    Module.Finite ℤ (Additive (𝓞 K)ˣ) := by
  have _ : Finite (Additive (NumberField.Units.torsion K)) :=
    (finite_and_rationalRank_unitsTorsion K).1
  have _ : Module.Finite ℤ (Additive (NumberField.Units.torsion K)) := moduleFinite_int_of_finite _
  have _ : Module.Finite ℤ (Fin (NumberField.Units.rank K) → ℤ) := Module.Finite.pi
  exact Module.Finite.equiv (addEquivToIntLinearEquiv (additiveUnitsEquivTorsionProdFree K).symm)

/-- **Dirichlet Rational Rank**: `rationalRank (Additive (𝓞 K)ˣ) = NumberField.Units.rank K`. -/
theorem rationalRank_additive_units (K : Type*) [Field K] [NumberField K] :
    rationalRank (Additive (𝓞 K)ˣ) = NumberField.Units.rank K := by
  have _ : Finite (Additive (NumberField.Units.torsion K)) :=
    (finite_and_rationalRank_unitsTorsion K).1
  rw [rationalRank_congr (additiveUnitsEquivTorsionProdFree K),
    rationalRank_prod_of_finite_left, rationalRank_fin_pi_int]

/-- Explicit place-count formula: `rank K = nrRealPlaces K + nrComplexPlaces K - 1`. -/
theorem units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one
    (K : Type*) [Field K] [NumberField K] :
    NumberField.Units.rank K = NumberField.InfinitePlace.nrRealPlaces K +
      NumberField.InfinitePlace.nrComplexPlaces K - 1 := by
  rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

/-- **Signature Formula for Unit Rank**: `rationalRank (Additive (𝓞 K)ˣ) = r₁ + r₂ - 1`. -/
theorem rationalRank_additive_units_eq_places (K : Type*) [Field K] [NumberField K] :
    rationalRank (Additive (𝓞 K)ˣ) = NumberField.InfinitePlace.nrRealPlaces K +
      NumberField.InfinitePlace.nrComplexPlaces K - 1 :=
  (rationalRank_additive_units K).trans (units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one K)

/-- The `ℤ`-torsion submodule of `Additive (𝓞 K)ˣ` has cardinality
`NumberField.Units.torsionOrder K`. -/
theorem natCard_torsion_additive_units (K : Type*) [Field K] :
    Nat.card (Submodule.torsion ℤ (Additive (𝓞 K)ˣ)) = NumberField.Units.torsionOrder K := by
  have hmem : ∀ x : Additive (𝓞 K)ˣ,
      x ∈ Submodule.torsion ℤ (Additive (𝓞 K)ˣ) ↔
        Additive.toMul x ∈ NumberField.Units.torsion K := fun x ↦ by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    constructor
    · rintro ⟨c, hc⟩
      rw [Submonoid.smul_def] at hc
      have hmul : (Additive.toMul x) ^ c.1 = 1 := congrArg Additive.toMul hc
      refine ⟨c.1.natAbs, Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp c.2), ?_⟩
      rcases Int.natAbs_eq c.1 with hpos | hneg
      · rwa [hpos, zpow_natCast] at hmul
      · rwa [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hmul
    · rintro ⟨n, hn, hpow⟩
      refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn.ne')⟩, ?_⟩
      apply Additive.toMul.injective
      change (Additive.toMul x) ^ (n : ℤ) = 1
      rw [zpow_natCast, hpow]
  let e : Submodule.torsion ℤ (Additive (𝓞 K)ˣ) ≃ NumberField.Units.torsion K :=
    { toFun := fun x ↦ ⟨Additive.toMul x.1, (hmem x.1).mp x.2⟩
      invFun := fun ζ ↦ ⟨Additive.ofMul ζ.1, (hmem (Additive.ofMul ζ.1)).mpr ζ.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact Nat.card_congr e

/-- **Unit Finiteness Criterion**: for every number field `K`, the unit group `(𝓞 K)ˣ` is finite if
and only if Dirichlet's unit rank `NumberField.Units.rank K` vanishes. -/
theorem finite_units_iff_rank_eq_zero (K : Type*) [Field K] [NumberField K] :
    Finite (𝓞 K)ˣ ↔ NumberField.Units.rank K = 0 := by
  have _ : Module.Finite ℤ (Additive (𝓞 K)ˣ) := moduleFinite_additive_units K
  rw [Additive.ofMul.finite_iff, finite_iff_rationalRank_eq_zero, rationalRank_additive_units]

/-- Dirichlet's unit rank vanishes if and only if `[K : ℚ] = 1` (so `K ≅ ℚ`) or `[K : ℚ] = 2` and
`K` is totally complex (an imaginary quadratic field). -/
theorem units_rank_eq_zero_iff_finrank_eq_one_or_imaginary_quadratic
    (K : Type*) [Field K] [NumberField K] :
    NumberField.Units.rank K = 0 ↔
      Module.finrank ℚ K = 1 ∨ (Module.finrank ℚ K = 2 ∧ NumberField.IsTotallyComplex K) := by
  have hdeg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcard := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have hpos : 0 < Fintype.card (NumberField.InfinitePlace K) := Fintype.card_pos
  rw [NumberField.Units.rank_eq_zero_iff_card_infinitePlace_eq_one, hcard,
    ← NumberField.nrRealPlaces_eq_zero_iff]
  omega

/-- **Exact Classification of Number Fields with Finite Unit Group**: for any number field `K`,
`(𝓞 K)ˣ` is finite if and only if `[K : ℚ] = 1` (`K ≅ ℚ`) or `[K : ℚ] = 2 ∧ IsTotallyComplex K`
(an imaginary quadratic extension of `ℚ`). -/
theorem units_finite_iff_finrank_eq_one_or_imaginary_quadratic
    (K : Type*) [Field K] [NumberField K] :
    Finite (𝓞 K)ˣ ↔
      Module.finrank ℚ K = 1 ∨ (Module.finrank ℚ K = 2 ∧ NumberField.IsTotallyComplex K) := by
  rw [finite_units_iff_rank_eq_zero, units_rank_eq_zero_iff_finrank_eq_one_or_imaginary_quadratic]

end DegreeOneUnits

/-! ### 6. Determinant splitting on `AlgebraicK1` and Euclidean domain `K₁` rank/finiteness -/

section AlgebraicK1Rank

/-- Additive form of the stabilized determinant splitting `K₁(R) ≃* Rˣ × SK₁(R)` over any
commutative ring `R` (`TauCeti.AlgebraicK1.detProdSpecialK1Equiv`). -/
def additiveAlgebraicK1DetSplitEquiv (R : Type*) [CommRing R] :
    Additive (TauCeti.AlgebraicK1 R) ≃+
      Additive Rˣ × Additive (PaperLib.Algebra.KTheory.SpecialK1 R) :=
  (MulEquiv.toAdditive (TauCeti.AlgebraicK1.detProdSpecialK1Equiv R)).trans
    (additiveProdEquiv Rˣ (PaperLib.Algebra.KTheory.SpecialK1 R))

theorem additiveAlgebraicK1DetSplitEquiv_fst (R : Type*) [CommRing R]
    (x : TauCeti.AlgebraicK1 R) :
    (additiveAlgebraicK1DetSplitEquiv R (Additive.ofMul x)).1 =
      Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK1.det R x) := by
  change Additive.ofMul (TauCeti.AlgebraicK1.detProdSpecialK1Equiv R x).1 = _
  rw [TauCeti.AlgebraicK1.detProdSpecialK1Equiv_apply]

theorem additiveAlgebraicK1DetSplitEquiv_symm_apply (R : Type*) [CommRing R]
    (u : Rˣ) (s : PaperLib.Algebra.KTheory.SpecialK1 R) :
    (additiveAlgebraicK1DetSplitEquiv R).symm (Additive.ofMul u, Additive.ofMul s) =
      Additive.ofMul (TauCeti.AlgebraicK1.ofUnits R u * s.1) := by
  change Additive.ofMul ((TauCeti.AlgebraicK1.detProdSpecialK1Equiv R).symm (u, s)) = _
  rw [TauCeti.AlgebraicK1.detProdSpecialK1Equiv_symm_apply]

/-- Additive determinant splitting specialized to the ring of integers `𝓞 K` of a field `K`:
`Additive K₁(𝓞 K) ≃+ Additive (𝓞 K)ˣ × Additive SK₁(𝓞 K)`. -/
def additiveAlgebraicK1RingOfIntegersEquiv (K : Type*) [Field K] :
    Additive (TauCeti.AlgebraicK1 (𝓞 K)) ≃+
      Additive (𝓞 K)ˣ × Additive (PaperLib.Algebra.KTheory.SpecialK1 (𝓞 K)) :=
  additiveAlgebraicK1DetSplitEquiv (𝓞 K)

/-- Over any commutative ring `R` whose special `K₁`-group `SK₁(R)` is `ℤ`-torsion, `K₁(R)` and
`Rˣ` have equal rational rank. -/
theorem rationalRank_algebraicK1_eq_units_of_isTorsion_specialK1 (R : Type*) [CommRing R]
    (hSK1 : Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.SpecialK1 R))) :
    rationalRank (Additive (TauCeti.AlgebraicK1 R)) = rationalRank (Additive Rˣ) := by
  rw [rationalRank_congr (additiveAlgebraicK1DetSplitEquiv R),
    rationalRank_prod_of_isTorsion_right _ hSK1]

/-- Over any commutative ring `R` with finite `SK₁(R)`, `rationalRank` of `K₁(R)` equals
`rationalRank` of `Rˣ`. -/
theorem rationalRank_algebraicK1_eq_units_of_finite_specialK1 (R : Type*) [CommRing R]
    [Finite (PaperLib.Algebra.KTheory.SpecialK1 R)] :
    rationalRank (Additive (TauCeti.AlgebraicK1 R)) = rationalRank (Additive Rˣ) := by
  have _ : Finite (Additive (PaperLib.Algebra.KTheory.SpecialK1 R)) :=
    Finite.of_equiv (PaperLib.Algebra.KTheory.SpecialK1 R) Additive.ofMul
  exact rationalRank_algebraicK1_eq_units_of_isTorsion_specialK1 R (isTorsion_of_finite _)

/-- For a number field `K` whose `SK₁(𝓞 K)` is `ℤ`-torsion, `K₁(𝓞 K)` has rational rank equal to
Dirichlet's unit rank `NumberField.Units.rank K = r₁ + r₂ - 1`. -/
theorem rationalRank_algebraicK1_ringOfIntegers_of_isTorsion_specialK1
    (K : Type*) [Field K] [NumberField K]
    (hSK1 : Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.SpecialK1 (𝓞 K)))) :
    rationalRank (Additive (TauCeti.AlgebraicK1 (𝓞 K))) = NumberField.Units.rank K := by
  rw [rationalRank_algebraicK1_eq_units_of_isTorsion_specialK1 (𝓞 K) hSK1,
    rationalRank_additive_units]

/-- Over any Euclidean domain `R`, elementary matrix generation kills `SK₁(R)`, yielding a canonical
additive isomorphism `Additive K₁(R) ≃+ Additive Rˣ`. -/
def additiveAlgebraicK1EquivUnitsOfEuclideanDomain (R : Type*) [EuclideanDomain R] :
    Additive (TauCeti.AlgebraicK1 R) ≃+ Additive Rˣ :=
  MulEquiv.toAdditive (TauCeti.AlgebraicK1.detEquivOfEuclideanDomain R)

/-- Unconditional `K₁` rational rank identity over any Euclidean domain `R`. -/
theorem rationalRank_algebraicK1_of_euclideanDomain (R : Type*) [EuclideanDomain R] :
    rationalRank (Additive (TauCeti.AlgebraicK1 R)) = rationalRank (Additive Rˣ) :=
  rationalRank_congr (additiveAlgebraicK1EquivUnitsOfEuclideanDomain R)

/-- Over any Euclidean domain `R`, `AlgebraicK1 R` is finite if and only if `Rˣ` is finite. -/
theorem finite_algebraicK1_iff_finite_units_of_euclideanDomain (R : Type*) [EuclideanDomain R] :
    Finite (TauCeti.AlgebraicK1 R) ↔ Finite Rˣ :=
  (TauCeti.AlgebraicK1.detEquivOfEuclideanDomain R).toEquiv.finite_iff

/-- Over any Euclidean domain `R` with finite unit group `Rˣ`, `AlgebraicK1 R` is finite and has
vanishing rational rank. -/
theorem rationalRank_algebraicK1_eq_zero_of_euclideanDomain_of_finite_units
    (R : Type*) [EuclideanDomain R] [Finite Rˣ] :
    Finite (TauCeti.AlgebraicK1 R) ∧ rationalRank (Additive (TauCeti.AlgebraicK1 R)) = 0 := by
  have _ : Finite (Additive Rˣ) := Finite.of_equiv Rˣ Additive.ofMul
  exact ⟨(finite_algebraicK1_iff_finite_units_of_euclideanDomain R).mpr ‹_›,
    (rationalRank_algebraicK1_of_euclideanDomain R).trans (rationalRank_eq_zero_of_finite _)⟩

end AlgebraicK1Rank

/-! ### 7. Concrete witnesses: `ℚ` / `ℤ`, `GaussianInt`, and `ℚ(√-5)` -/

section ConcreteWitnesses

/-- Complete degree-`0` and degree-`1` rank and finiteness witness on `K = ℚ` and `ℤ`:
`Units.rank ℚ = 0`, `Finite ℤˣ`, `|ℤˣ| = 2`, `rationalRank (Additive ℤˣ) = 0`,
`Finite (AlgebraicK1 ℤ)`, `|AlgebraicK1 ℤ| = 2`, `rationalRank (Additive (AlgebraicK1 ℤ)) = 0`,
`rationalRank (DedekindK0Model ℚ) = 1`, and `rationalRank K₀(ℤ) = 1`. -/
theorem rat_k0_k1_summary :
    NumberField.Units.rank ℚ = 0 ∧ Finite ℤˣ ∧ Nat.card ℤˣ = 2 ∧ rationalRank (Additive ℤˣ) = 0 ∧
      Finite (TauCeti.AlgebraicK1 ℤ) ∧ Nat.card (TauCeti.AlgebraicK1 ℤ) = 2 ∧
      rationalRank (Additive (TauCeti.AlgebraicK1 ℤ)) = 0 ∧
      rationalRank (DedekindK0Model ℚ) = 1 ∧
      rationalRank (TauCeti.ExactK0.{0} (TauCeti.finiteProjectiveModulesExactStructure ℤ)) = 1 := by
  have hrkQ : NumberField.Units.rank ℚ = 0 :=
    NumberField.Units.rank_eq_zero_of_finrank_eq_one ℚ (Module.finrank_self ℚ)
  have hcardZ : Nat.card ℤˣ = 2 := by
    rw [Nat.card_congr TauCeti.intUnitsMulEquivZModTwo.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hfinZ : Finite ℤˣ := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨hfinK1, hrkK1⟩ := rationalRank_algebraicK1_eq_zero_of_euclideanDomain_of_finite_units ℤ
  have hcardK1 : Nat.card (TauCeti.AlgebraicK1 ℤ) = 2 :=
    (Nat.card_congr TauCeti.AlgebraicK1.detEquivInt.toEquiv).trans hcardZ
  have _ : Finite (Additive ℤˣ) := Finite.of_equiv ℤˣ Additive.ofMul
  exact ⟨hrkQ, hfinZ, hcardZ, rationalRank_eq_zero_of_finite _, hfinK1, hcardK1, hrkK1,
    rationalRank_dedekindK0Model ℚ,
    (rationalRank_congr TauCeti.intProjectiveK0Equiv).trans rationalRank_int⟩

/-- Characterization of units in `GaussianInt = ℤ[i]`: `z` is a unit iff `z ∈ {±1, ±i}`. -/
theorem gaussianInt_isUnit_iff_mem_four (z : GaussianInt) :
    IsUnit z ↔ z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ := by
  rw [← Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0)]
  change z.re * z.re - (-1 : ℤ) * z.im * z.im = 1 ↔ _
  constructor
  · intro h
    have hsq : z.re * z.re + z.im * z.im = 1 := by linarith
    have hre_nonneg : 0 ≤ z.re * z.re := mul_self_nonneg z.re
    have him_nonneg : 0 ≤ z.im * z.im := mul_self_nonneg z.im
    by_cases him0 : z.im = 0
    · rw [him0, mul_zero, add_zero] at hsq
      rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
      · exact Or.inl (Zsqrtd.ext h1 him0)
      · exact Or.inr (Or.inl (Zsqrtd.ext hm1 him0))
    · have him_pos : 1 ≤ z.im * z.im := by
        have him_sq_ne : z.im * z.im ≠ 0 := mul_ne_zero him0 him0
        omega
      have hre0 : z.re = 0 := mul_self_eq_zero.mp (by omega : z.re * z.re = 0)
      rcases mul_self_eq_one_iff.mp (by omega : z.im * z.im = 1) with h1 | hm1
      · exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext hre0 h1)))
      · exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext hre0 hm1)))
  · rintro (rfl | rfl | rfl | rfl)
    all_goals norm_num

/-- Bijection between `GaussianIntˣ` (`ℤ[i]ˣ`) and `Fin 4` enumerating `{1, -1, i, -i}`. -/
def gaussianIntUnitsEquivFinFour : GaussianIntˣ ≃ Fin 4 := by
  let u₀ : GaussianIntˣ := ⟨⟨1, 0⟩, ⟨1, 0⟩, by decide, by decide⟩
  let u₁ : GaussianIntˣ := ⟨⟨-1, 0⟩, ⟨-1, 0⟩, by decide, by decide⟩
  let u₂ : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
  let u₃ : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩
  refine
    { toFun := fun u ↦ if (u : GaussianInt) = ⟨1, 0⟩ then 0 else
        if (u : GaussianInt) = ⟨-1, 0⟩ then 1 else if (u : GaussianInt) = ⟨0, 1⟩ then 2 else 3
      invFun := fun | ⟨0, _⟩ => u₀ | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂ | ⟨3, _⟩ => u₃
      left_inv := fun u ↦ ?_
      right_inv := fun k ↦ ?_ }
  · rcases (gaussianInt_isUnit_iff_mem_four u.1).mp u.isUnit with h | h | h | h
    · exact Units.ext (by simp [h, u₀])
    · exact Units.ext (by simp [h, (by decide : (⟨-1, 0⟩ : GaussianInt) ≠ ⟨1, 0⟩), u₁])
    · exact Units.ext (by simp [h, (by decide : (⟨0, 1⟩ : GaussianInt) ≠ ⟨1, 0⟩),
        (by decide : (⟨0, 1⟩ : GaussianInt) ≠ ⟨-1, 0⟩), u₂])
    · exact Units.ext (by simp [h, (by decide : (⟨0, -1⟩ : GaussianInt) ≠ ⟨1, 0⟩),
        (by decide : (⟨0, -1⟩ : GaussianInt) ≠ ⟨-1, 0⟩),
        (by decide : (⟨0, -1⟩ : GaussianInt) ≠ ⟨0, 1⟩), u₃])
  · fin_cases k
    all_goals decide

/-- Complete `K₁` witness on the Euclidean ring of Gaussian integers `ℤ[i]`:
`Finite GaussianIntˣ`, `|GaussianIntˣ| = 4`, `Finite (AlgebraicK1 GaussianInt)`,
`|AlgebraicK1 GaussianInt| = 4`, and `rationalRank (Additive (AlgebraicK1 GaussianInt)) = 0`. -/
theorem natCard_algebraicK1_gaussianInt :
    Finite GaussianIntˣ ∧ Nat.card GaussianIntˣ = 4 ∧
      Finite (TauCeti.AlgebraicK1 GaussianInt) ∧
      Nat.card (TauCeti.AlgebraicK1 GaussianInt) = 4 ∧
      rationalRank (Additive (TauCeti.AlgebraicK1 GaussianInt)) = 0 := by
  have hfinU : Finite GaussianIntˣ := Finite.of_equiv (Fin 4) gaussianIntUnitsEquivFinFour.symm
  have hcardU : Nat.card GaussianIntˣ = 4 :=
    (Nat.card_congr gaussianIntUnitsEquivFinFour).trans (Nat.card_fin 4)
  obtain ⟨hfinK1, hrkK1⟩ :=
    rationalRank_algebraicK1_eq_zero_of_euclideanDomain_of_finite_units GaussianInt
  have hcardK1 : Nat.card (TauCeti.AlgebraicK1 GaussianInt) = 4 := by
    rw [Nat.card_congr (TauCeti.AlgebraicK1.detEquivOfEuclideanDomain GaussianInt).toEquiv, hcardU]
  exact ⟨hfinU, hcardU, hfinK1, hcardK1, hrkK1⟩

/-- Concrete witness on the imaginary quadratic field `K = ℚ(√-5)` with nontrivial ideal class
group (`h_K = 2`): `[K : ℚ] = 2`, `IsTotallyComplex K`, `Units.rank K = 0`, `Finite (𝓞 K)ˣ`,
`|torsion(DedekindK0Model K)| = 2`, and `rationalRank (DedekindK0Model K) = 1`. -/
theorem sqrtNegFive_k0_and_units_summary :
    let K := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    Module.finrank ℚ K = 2 ∧ NumberField.IsTotallyComplex K ∧ NumberField.Units.rank K = 0 ∧
      Finite (𝓞 K)ˣ ∧ Nat.card (Submodule.torsion ℤ (DedekindK0Model K)) = 2 ∧
      rationalRank (DedekindK0Model K) = 1 := by
  intro K
  have hdeg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hsq : (QuadraticAlgebra.omega : K) ^ 2 = algebraMap ℚ K (-5 : ℚ) := by
    have h1 : (QuadraticAlgebra.omega : K) ^ 2 = algebraMap ℤ K (-5 : ℤ) :=
      QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (-5 : ℤ))
    rw [h1, IsScalarTower.algebraMap_apply ℤ ℚ K]
    rfl
  have htc : NumberField.IsTotallyComplex K :=
    NumberField.isTotallyComplex_of_sq_ratCast_of_neg hsq (by norm_num)
  have hrk : NumberField.Units.rank K = 0 :=
    NumberField.Units.rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two K hdeg
  have htor : Nat.card (Submodule.torsion ℤ (DedekindK0Model K)) = 2 := by
    rw [(natCard_torsion_dedekindK0Model K).2, TauCeti.NumberField.SqrtNegFive.classNumber_eq_two]
  exact ⟨hdeg, htc, hrk, (finite_units_iff_rank_eq_zero K).mpr hrk, htor,
    rationalRank_dedekindK0Model K⟩

end ConcreteWitnesses

/-! ### 8. Sharpness counterexamples: real quadratic `ℚ(√2)`, `ℤ[1/2]`, and `ℕ →₀ ZMod 2` -/

section SharpnessCounterexamples

/-- Sharpness of `IsTotallyComplex K` in degree `2`: every totally real quadratic field `K` has
`Units.rank K = 1`, `rationalRank (Additive (𝓞 K)ˣ) = 1`, and an infinite unit group `(𝓞 K)ˣ`. -/
theorem infinite_units_of_finrank_eq_two_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hdeg : Module.finrank ℚ K = 2) :
    NumberField.Units.rank K = 1 ∧ rationalRank (Additive (𝓞 K)ˣ) = 1 ∧ Infinite (𝓞 K)ˣ := by
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  have hrk : NumberField.Units.rank K = 1 :=
    NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hdeg
      (NumberField.IsTotallyReal.isReal w)
  have hrat : rationalRank (Additive (𝓞 K)ˣ) = 1 := (rationalRank_additive_units K).trans hrk
  have hinf : Infinite (𝓞 K)ˣ := by
    rw [← not_finite_iff_infinite, finite_units_iff_rank_eq_zero, hrk]
    exact one_ne_zero
  exact ⟨hrk, hrat, hinf⟩

local instance instFactNotIsSquareTwoInt : Fact (¬ IsSquare (2 : ℤ)) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_⟩
  by_cases hle : r ≤ 1
  · by_cases hge : -1 ≤ r
    · interval_cases r
      all_goals omega
    · nlinarith
  · nlinarith

/-- Concrete real quadratic witness `K = ℚ(√2) = QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0`:
`[K : ℚ] = 2`, `Units.rank K = 1`, `rationalRank (Additive (𝓞 K)ˣ) = 1`, and `Infinite (𝓞 K)ˣ`. -/
theorem infinite_units_sqrtTwo :
    let K := QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0
    Module.finrank ℚ K = 2 ∧ NumberField.Units.rank K = 1 ∧
      rationalRank (Additive (𝓞 K)ˣ) = 1 ∧ Infinite (𝓞 K)ˣ := by
  intro K
  let θ : 𝓞 K := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 2))
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 - 2 := by
    simpa using QuadraticAlgebra.minpoly_integralSqrt_omega (d := 2)
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ :=
    QuadraticAlgebra.adjoin_integralSqrt_omega (d := 2)
  have hrk : NumberField.Units.rank K = 1 := TauCeti.NumberField.Sqrt2.units_rank_eq_one hmin hgen
  have hinf : Infinite (𝓞 K)ˣ := by
    rw [← not_finite_iff_infinite, finite_units_iff_rank_eq_zero, hrk]
    exact one_ne_zero
  exact ⟨TauCeti.NumberField.Sqrt2.finrank_eq_two hmin hgen, hrk,
    (rationalRank_additive_units K).trans hrk, hinf⟩

/-- Canonical injective ring embedding `ℤ[1/2] →+* ℚ` of `Localization.Away (2 : ℤ)`. -/
def dyadicToRat : Localization.Away (2 : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (2 : ℤ) (g := algebraMap ℤ ℚ) (IsUnit.mk0 (2 : ℚ) (by norm_num))

private lemma dyadicToRat_algebraMap (a : ℤ) :
    dyadicToRat (algebraMap ℤ (Localization.Away (2 : ℤ)) a) = (a : ℚ) :=
  IsLocalization.Away.lift_eq (x := (2 : ℤ)) _ a

private lemma dyadicToRat_injective : Function.Injective dyadicToRat := by
  refine (injective_iff_map_eq_zero dyadicToRat).mpr fun s hs ↦ ?_
  let p := IsLocalization.Away.sec (2 : ℤ) s
  have hsec := IsLocalization.Away.sec_spec (2 : ℤ) s
  have hmap := congrArg dyadicToRat hsec
  rw [map_mul, hs, zero_mul, dyadicToRat_algebraMap] at hmap
  have hp1 : p.1 = 0 := Int.cast_eq_zero.mp hmap.symm
  have hunit : IsUnit (algebraMap ℤ (Localization.Away (2 : ℤ)) ((2 : ℤ) ^ p.2)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (2 : ℤ)).pow p.2
  rw [hp1, map_zero] at hsec
  exact hunit.mul_left_eq_zero.mp hsec

/-- The fundamental dyadic unit `2 ∈ (ℤ[1/2])ˣ`. -/
def dyadicTwoUnit : (Localization.Away (2 : ℤ))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ)).unit

/-- Group homomorphism `ℤˣ × Multiplicative ℤ →* (ℤ[1/2])ˣ` sending `(u, ofAdd n)` to `u · 2ⁿ`. -/
def dyadicUnitsFromProd : ℤˣ × Multiplicative ℤ →* (Localization.Away (2 : ℤ))ˣ where
  toFun p :=
    Units.map (algebraMap ℤ (Localization.Away (2 : ℤ))).toMonoidHom p.1 *
      dyadicTwoUnit ^ Multiplicative.toAdd p.2
  map_one' := by simp
  map_mul' p q := by
    change Units.map _ (p.1 * q.1) * dyadicTwoUnit ^ (Multiplicative.toAdd p.2 +
        Multiplicative.toAdd q.2) = _
    rw [map_mul, zpow_add, mul_mul_mul_comm]

private lemma dyadicToRat_dyadicUnitsFromProd (u : ℤˣ) (n : ℤ) :
    dyadicToRat ((dyadicUnitsFromProd (u, Multiplicative.ofAdd n)).1) =
      ((u : ℤ) : ℚ) * (2 : ℚ) ^ n := by
  have hunit_q : (Units.map dyadicToRat.toMonoidHom dyadicTwoUnit : ℚˣ) =
      Units.mk0 (2 : ℚ) (by norm_num) := Units.ext (dyadicToRat_algebraMap 2)
  have hzpow :
      dyadicToRat (((dyadicTwoUnit ^ n : (Localization.Away (2 : ℤ))ˣ)).1) = (2 : ℚ) ^ n := by
    change ((Units.map dyadicToRat.toMonoidHom (dyadicTwoUnit ^ n) : ℚˣ) : ℚ) = (2 : ℚ) ^ n
    rw [map_zpow, hunit_q, Units.val_zpow_eq_zpow_val]
    rfl
  change dyadicToRat (algebraMap ℤ (Localization.Away (2 : ℤ)) (u : ℤ) *
      ((dyadicTwoUnit ^ n : (Localization.Away (2 : ℤ))ˣ)).1) = _
  rw [map_mul, dyadicToRat_algebraMap, hzpow]

/-- Bijectivity of `dyadicUnitsFromProd : ℤˣ × Multiplicative ℤ →* (ℤ[1/2])ˣ`. -/
theorem dyadicUnitsFromProd_bijective : Function.Bijective dyadicUnitsFromProd := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨u, m⟩ hm
    rw [MonoidHom.mem_ker] at hm
    let n : ℤ := Multiplicative.toAdd m
    have hq : ((u : ℤ) : ℚ) * (2 : ℚ) ^ n = 1 := by
      have h1 := congrArg (fun v : (Localization.Away (2 : ℤ))ˣ ↦ dyadicToRat v.1) hm
      have h2 : dyadicToRat ((dyadicUnitsFromProd (u, m)).1) = ((u : ℤ) : ℚ) * (2 : ℚ) ^ n :=
        dyadicToRat_dyadicUnitsFromProd u n
      rw [← h2, h1, Units.val_one, map_one]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ n := zpow_pos (by norm_num : (0 : ℚ) < 2) n
    have hu1 : u = 1 := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · rfl
      · exfalso
        change (-1 : ℚ) * (2 : ℚ) ^ n = 1 at hq
        linarith
    subst hu1
    simp only [Units.val_one, Int.cast_one, one_mul] at hq
    have hn0 : n = 0 := (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2)
      (by norm_num : (2 : ℚ) ≠ 1)).mp hq
    have hm1 : m = 1 := Multiplicative.toAdd.injective hn0
    rw [hm1]
    exact Subgroup.one_mem ⊥
  · intro v
    let p := IsLocalization.Away.sec (2 : ℤ) v.1
    let q := IsLocalization.Away.sec (2 : ℤ) (v⁻¹).1
    have hp := IsLocalization.Away.sec_spec (2 : ℤ) v.1
    have hq := IsLocalization.Away.sec_spec (2 : ℤ) (v⁻¹).1
    have hprod_loc :
        algebraMap ℤ (Localization.Away (2 : ℤ)) (p.1 * q.1) =
          algebraMap ℤ (Localization.Away (2 : ℤ)) ((2 : ℤ) ^ (p.2 + q.2)) := by
      rw [map_mul, ← hp, ← hq, pow_add, map_mul]
      calc
        v.1 * algebraMap ℤ _ (2 ^ p.2) * ((v⁻¹).1 * algebraMap ℤ _ (2 ^ q.2)) =
            (v.1 * (v⁻¹).1) * (algebraMap ℤ _ (2 ^ p.2) * algebraMap ℤ _ (2 ^ q.2)) := by ring
        _ = algebraMap ℤ _ (2 ^ p.2) * algebraMap ℤ _ (2 ^ q.2) := by rw [v.mul_inv, one_mul]
    have hprod_int : p.1 * q.1 = (2 : ℤ) ^ (p.2 + q.2) := by
      have hrat := congrArg dyadicToRat hprod_loc
      rw [dyadicToRat_algebraMap, dyadicToRat_algebraMap] at hrat
      exact Int.cast_injective hrat
    have hdvd : p.1.natAbs ∣ 2 ^ (p.2 + q.2) :=
      ⟨q.1.natAbs, by simpa [Int.natAbs_mul, Int.natAbs_pow] using
        (congrArg Int.natAbs hprod_int).symm⟩
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hp_eq : p.1 = (2 : ℤ) ^ k ∨ p.1 = -((2 : ℤ) ^ k) := by
      have hcast : (p.1.natAbs : ℤ) = (2 : ℤ) ^ k := by exact_mod_cast hk
      simpa [hcast] using Int.natAbs_eq p.1
    obtain ⟨u, hu⟩ : ∃ u : ℤˣ, p.1 = (u : ℤ) * (2 : ℤ) ^ k :=
      hp_eq.elim (fun h ↦ ⟨1, by simp [h]⟩) (fun h ↦ ⟨-1, by simp [h]⟩)
    refine ⟨(u, Multiplicative.ofAdd ((k : ℤ) - (p.2 : ℤ))), Units.ext (dyadicToRat_injective ?_)⟩
    rw [dyadicToRat_dyadicUnitsFromProd]
    have hvp : dyadicToRat v.1 * (2 : ℚ) ^ p.2 = ((u : ℤ) : ℚ) * (2 : ℚ) ^ k := by
      have hmap := congrArg dyadicToRat hp
      rw [map_mul, dyadicToRat_algebraMap, dyadicToRat_algebraMap, hu] at hmap
      simpa using hmap
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast, ← mul_div_assoc,
      div_eq_iff (pow_ne_zero p.2 (by norm_num : (2 : ℚ) ≠ 0))]
    exact hvp.symm

/-- Explicit group isomorphism `(ℤ[1/2])ˣ ≃* ℤˣ × Multiplicative ℤ` for the dyadic `S`-integers
`Localization.Away (2 : ℤ)`, generated by `-1` and `2`. -/
def dyadicUnitsEquiv : (Localization.Away (2 : ℤ))ˣ ≃* ℤˣ × Multiplicative ℤ :=
  (MulEquiv.ofBijective dyadicUnitsFromProd dyadicUnitsFromProd_bijective).symm

/-- Additive form of `dyadicUnitsEquiv`: `Additive (ℤ[1/2])ˣ ≃+ Additive ℤˣ × ℤ`. -/
def additiveDyadicUnitsEquiv : Additive (Localization.Away (2 : ℤ))ˣ ≃+ Additive ℤˣ × ℤ :=
  (MulEquiv.toAdditive dyadicUnitsEquiv).trans (additiveProdEquiv ℤˣ (Multiplicative ℤ))

/-- Sharpness of integral closure / properness on `S`-integers: inverting the single prime `2` in
`ℤ` raises the unit rational rank from `0` to `1` and makes both `(ℤ[1/2])ˣ` and `K₁(ℤ[1/2])`
infinite. -/
theorem rationalRank_additive_dyadicUnits :
    Module.Finite ℤ (Additive (Localization.Away (2 : ℤ))ˣ) ∧
      rationalRank (Additive (Localization.Away (2 : ℤ))ˣ) = 1 ∧
      rationalRank (Additive (Localization.Away (2 : ℤ))ˣ) ≠ 0 ∧
      Infinite (Localization.Away (2 : ℤ))ˣ ∧
      Infinite (TauCeti.AlgebraicK1 (Localization.Away (2 : ℤ))) := by
  have _ : Finite ℤˣ := rat_k0_k1_summary.2.1
  have _ : Finite (Additive ℤˣ) := Finite.of_equiv ℤˣ Additive.ofMul
  have _ : Module.Finite ℤ (Additive ℤˣ) := moduleFinite_int_of_finite _
  have _ : Module.Finite ℤ (Additive (Localization.Away (2 : ℤ))ˣ) :=
    Module.Finite.equiv (addEquivToIntLinearEquiv additiveDyadicUnitsEquiv.symm)
  have hrk : rationalRank (Additive (Localization.Away (2 : ℤ))ˣ) = 1 := by
    rw [rationalRank_congr additiveDyadicUnitsEquiv, rationalRank_prod_of_finite_left,
      rationalRank_int]
  have _ : Infinite (Additive (Localization.Away (2 : ℤ))ˣ) := by
    rw [infinite_iff_rationalRank_pos, hrk]
    exact Nat.zero_lt_one
  have hinfU : Infinite (Localization.Away (2 : ℤ))ˣ :=
    Infinite.of_injective Additive.toMul Additive.toMul.injective
  have hinfK1 : Infinite (TauCeti.AlgebraicK1 (Localization.Away (2 : ℤ))) :=
    Infinite.of_surjective (PaperLib.Algebra.KTheory.AlgebraicK1.det (Localization.Away (2 : ℤ)))
      (TauCeti.AlgebraicK1.det_surjective _)
  exact ⟨‹_›, hrk, by omega, hinfU, hinfK1⟩

/-- Sharpness of the finite-generation hypothesis `[Module.Finite ℤ A]` in
`finite_iff_rationalRank_eq_zero`: the infinite elementary `2`-torsion group `ℕ →₀ ZMod 2` has
`rationalRank (ℕ →₀ ZMod 2) = 0` yet is `Infinite`. -/
theorem sharpness_nonFG_torsion_finsupp_zmodTwo :
    Module.IsTorsion ℤ (ℕ →₀ ZMod 2) ∧
      rationalRank (ℕ →₀ ZMod 2) = 0 ∧
      Infinite (ℕ →₀ ZMod 2) := by
  have htor : Module.IsTorsion ℤ (ℕ →₀ ZMod 2) := fun f ↦
    ⟨⟨(2 : ℤ), mem_nonZeroDivisors_of_ne_zero (by decide)⟩, Finsupp.ext fun n ↦ by
      change ((2 : ℕ) : ℤ) • f n = 0
      rw [natCast_zsmul, nsmul_eq_mul, (by decide : ((2 : ℕ) : ZMod 2) = 0), zero_mul]⟩
  have hinf : Infinite (ℕ →₀ ZMod 2) :=
    Infinite.of_injective (fun n : ℕ ↦ Finsupp.single n (1 : ZMod 2)) fun m n hmn ↦ by
      by_contra hne
      dsimp only at hmn
      have hm : Finsupp.single m (1 : ZMod 2) m = 1 := Finsupp.single_eq_same
      have hn : Finsupp.single n (1 : ZMod 2) m = 0 := by simp [hne]
      rw [hmn, hn] at hm
      exact one_ne_zero hm.symm
  exact ⟨htor, rationalRank_eq_zero_of_isTorsion htor, hinf⟩

end SharpnessCounterexamples

end PaperLib.Algebra.KTheory.DedekindRank

end
