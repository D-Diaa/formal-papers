module

public import PaperLib.Combinatorics.RiordanGroup.Bisection
public import PaperLib.Combinatorics.RiordanGroup.Subgroups
public import Mathlib.GroupTheory.SemidirectProduct

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Matrix Representation, Semidirect Decomposition, and Aerated Appell Subgroup

This module connects the bundled `RiordanArray R` group (`PaperLib.Combinatorics.RiordanGroup`)
to the lower-triangular infinite matrix algebra `Matrix.LowerTriangularInf R`, bivariate and
row-sum generating functions, the explicit semidirect product decomposition
`RiordanArray R ≃* R⟦X⟧ˣ ⋊[lagrangeAction] (TauCeti.FormalCoordinate R)ᵐᵒᵖ`, and Barry's
aerated Appell subgroup `{(g(X^2), X) : g ∈ R⟦X⟧ˣ}`.

## Main declarations

* `RiordanArray.entry_eq_riordanCoeff`, `RiordanArray.isProperRiordanPair`,
  `RiordanArray.ofProperPair`: bridge to `PaperLib.PowerSeries.riordanCoeff` and
  `PowerSeries.orderSet`.
* `RiordanArray.act`, `RiordanArray.actLinearMap`, `RiordanArray.instDistribMulAction`,
  `RiordanArray.actLinearEquiv`: `R`-linear distributive group action of `RiordanArray R` on `R⟦X⟧`.
* `RiordanArray.toLowerTriangular`, `RiordanArray.toLowerTriangularHom`,
  `RiordanArray.toLowerTriangular_injective`, `RiordanArray.truncGLHom`,
  `RiordanArray.forall_riordanTrunc_eq_iff`: faithful representations into
  `Matrix.LowerTriangularInf R` and `Matrix.GeneralLinearGroup (Fin N) R`.
* `RiordanArray.bivGenFun_entry`, `RiordanArray.rowSumSeries_entry`: rational bivariate and
  row-sum generating series of `D.entry`.
* `RiordanArray.appellSubgroup_normal`, `RiordanArray.appellSubgroup_sup_lagrangeSubgroup`,
  `RiordanArray.appellSubgroup_isComplement'`, `RiordanArray.lagrangeAction`,
  `RiordanArray.equivSemidirectProduct`: normal complement and semidirect product isomorphism.
* `RiordanArray.appell`, `RiordanArray.aeratedAppell`, `RiordanArray.aeratedAppellSubgroup`,
  `RiordanArray.aeratedAppellSubgroup_le_appellSubgroup`,
  `RiordanArray.aeratedAppellSubgroup_le_checkerboardSubgroup`,
  `RiordanArray.aeratedAppellSubgroup_eq_appell_inf_checkerboard`,
  `RiordanArray.unitsEquivAeratedAppell`: Appell and aerated Appell constructors and subgroup
  isomorphism `R⟦X⟧ˣ ≃* aeratedAppellSubgroup R`.
-/

public section
noncomputable section

namespace RiordanArray

open PowerSeries PaperLib.PowerSeries
open scoped BigOperators

section

variable {R : Type*} [CommRing R]

/-! ### 1. Matrix Representation, Group Action, and Generating Series -/

/-- Entrywise agreement between `D.entry` and
`PaperLib.PowerSeries.riordanCoeff D.d D.h.toPowerSeries`. -/
theorem entry_eq_riordanCoeff (D : RiordanArray R) (n k : ℕ) :
    D.entry n k = riordanCoeff D.d D.h.toPowerSeries n k := by
  rfl

/-- Every proper Riordan array `(d, h)` gives a proper Riordan pair `(d, h) ∈
orderSet R 0 × orderSet R 1`. -/
theorem isProperRiordanPair (D : RiordanArray R) :
    IsProperRiordanPair D.d D.h.toPowerSeries :=
  isProperRiordanPair_iff.mpr
    ⟨mem_orderSet_zero_iff.mpr D.isUnit_constantCoeff_d, D.h.toPowerSeries_mem_orderSet_one⟩

/-- Constructing a bundled `RiordanArray R` from a `PowerSeries.IsProperRiordanPair` proof. -/
def ofProperPair {g f : R⟦X⟧} (hgf : IsProperRiordanPair g f) : RiordanArray R where
  d := g
  isUnit_constantCoeff_d := mem_orderSet_zero_iff.mp (isProperRiordanPair_iff.mp hgf).1
  h := (formalCoordinateEquivOrderSetOne R).symm ⟨f, (isProperRiordanPair_iff.mp hgf).2⟩

/-- Definitional expansion of `RiordanArray.ofProperPair`. -/
theorem ofProperPair_def {g f : R⟦X⟧} (hgf : IsProperRiordanPair g f) :
    ofProperPair hgf =
      ⟨g, mem_orderSet_zero_iff.mp (isProperRiordanPair_iff.mp hgf).1,
        (formalCoordinateEquivOrderSetOne R).symm ⟨f, (isProperRiordanPair_iff.mp hgf).2⟩⟩ := by
  rfl

@[simp]
theorem d_ofProperPair {g f : R⟦X⟧} (hgf : IsProperRiordanPair g f) :
    (ofProperPair hgf).d = g := by
  rfl

@[simp]
theorem toPowerSeries_h_ofProperPair {g f : R⟦X⟧} (hgf : IsProperRiordanPair g f) :
    (ofProperPair hgf).h.toPowerSeries = f :=
  formalCoordinateEquivOrderSetOne_symm_toPowerSeries ⟨f, (isProperRiordanPair_iff.mp hgf).2⟩

/-- Weighted substitution action `D.act u = D.d * u.subst D.h.toPowerSeries` of `D : RiordanArray R`
on `R⟦X⟧`. -/
def act (D : RiordanArray R) (u : R⟦X⟧) : R⟦X⟧ :=
  D.d * u.subst D.h.toPowerSeries

/-- Definitional expansion of `RiordanArray.act`. -/
theorem act_def (D : RiordanArray R) (u : R⟦X⟧) :
    D.act u = D.d * u.subst D.h.toPowerSeries := by
  rfl

@[simp]
theorem act_one (D : RiordanArray R) : D.act 1 = D.d := by
  rw [act_def, subst_one, mul_one]

@[simp]
theorem act_X (D : RiordanArray R) : D.act X = D.d * D.h.toPowerSeries := by
  rw [act_def, subst_X D.h.hasSubst]

/-- `D.act` bundled as an `R`-linear endomorphism of `R⟦X⟧`. -/
def actLinearMap (D : RiordanArray R) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun := D.act
  map_add' u v := by simp only [act_def, subst_add D.h.hasSubst]; ring
  map_smul' r u := by
    have hs : (r • u).subst D.h.toPowerSeries = r • u.subst D.h.toPowerSeries := by
      rw [← coe_substAlgHom D.h.hasSubst, map_smul, coe_substAlgHom]
    rw [RingHom.id_apply, act_def, act_def, hs, mul_smul_comm]

@[simp]
theorem actLinearMap_apply (D : RiordanArray R) (u : R⟦X⟧) : D.actLinearMap u = D.act u := by
  rfl

/-- Scalar action of `RiordanArray R` on `R⟦X⟧` via `RiordanArray.act`. -/
instance instSMul : SMul (RiordanArray R) R⟦X⟧ :=
  ⟨act⟩

/-- Definitional unfolding of `RiordanArray R` acting on `R⟦X⟧`. -/
theorem smul_def (D : RiordanArray R) (u : R⟦X⟧) : D • u = D.d * u.subst D.h.toPowerSeries := by
  rfl

/-- Distributive multiplicative action of `RiordanArray R` on `R⟦X⟧`. -/
instance instDistribMulAction : DistribMulAction (RiordanArray R) R⟦X⟧ where
  one_smul u := by
    rw [smul_def, d_one, h_one, TauCeti.FormalCoordinate.toPowerSeries_one, X_subst, one_mul]
  mul_smul D₁ D₂ u := by
    simp only [smul_def, d_mul, h_mul, ← TauCeti.FormalCoordinate.subst_subst D₂.h D₁.h u,
      subst_mul D₁.h.hasSubst, mul_assoc]
  smul_zero D := by rw [smul_def, subst_zero, mul_zero]
  smul_add D u v := by simp only [smul_def, subst_add D.h.hasSubst]; ring

/-- Commutativity between the `RiordanArray R` action and `R`-scalar multiplication on `R⟦X⟧`. -/
instance instSMulCommClass : SMulCommClass (RiordanArray R) R R⟦X⟧ where
  smul_comm D r u := map_smul D.actLinearMap r u

/-- Symmetric `SMulCommClass R (RiordanArray R) R⟦X⟧` instance. -/
instance instSMulCommClassSymm : SMulCommClass R (RiordanArray R) R⟦X⟧ :=
  SMulCommClass.symm (RiordanArray R) R R⟦X⟧

/-- Each proper Riordan array acts on `R⟦X⟧` as an `R`-linear automorphism. -/
def actLinearEquiv (D : RiordanArray R) : R⟦X⟧ ≃ₗ[R] R⟦X⟧ :=
  DistribMulAction.toLinearEquiv R R⟦X⟧ D

@[simp]
theorem actLinearEquiv_apply (D : RiordanArray R) (u : R⟦X⟧) : D.actLinearEquiv u = D.act u := by
  rfl

/-- The infinite lower-triangular matrix `D.toLowerTriangular : Matrix.LowerTriangularInf R`
associated with `D : RiordanArray R`. -/
def toLowerTriangular (D : RiordanArray R) : Matrix.LowerTriangularInf R where
  entry := D.entry
  entry_eq_zero_of_lt hnk := D.entry_eq_zero_of_lt hnk

/-- Definitional expansion of `RiordanArray.toLowerTriangular`. -/
theorem toLowerTriangular_def (D : RiordanArray R) :
    D.toLowerTriangular = ⟨D.entry, fun hnk ↦ D.entry_eq_zero_of_lt hnk⟩ := by
  rfl

@[simp]
theorem toLowerTriangular_entry (D : RiordanArray R) (n k : ℕ) :
    D.toLowerTriangular.entry n k = D.entry n k := by
  rfl

@[simp]
theorem truncAlgHom_toLowerTriangular (N : ℕ) (D : RiordanArray R) :
    Matrix.LowerTriangularInf.truncAlgHom R N D.toLowerTriangular =
      riordanTrunc N D.d D.h.toPowerSeries := by
  ext i j
  rw [Matrix.LowerTriangularInf.truncAlgHom_apply, riordanTrunc_apply, toLowerTriangular_entry,
    entry_def]

@[simp]
theorem toLowerTriangular_one : (1 : RiordanArray R).toLowerTriangular = 1 := by
  ext n k
  rw [toLowerTriangular_entry, entry_one, Matrix.LowerTriangularInf.one_entry]

@[simp]
theorem toLowerTriangular_mul (D₁ D₂ : RiordanArray R) :
    (D₁ * D₂).toLowerTriangular = D₁.toLowerTriangular * D₂.toLowerTriangular := by
  ext n k
  rw [toLowerTriangular_entry, entry_mul, Matrix.LowerTriangularInf.mul_entry]
  simp only [toLowerTriangular_entry]

/-- Faithfulness: `RiordanArray.toLowerTriangular` is injective. -/
theorem toLowerTriangular_injective : Function.Injective (toLowerTriangular (R := R)) :=
  fun _ _ h ↦ ext_entry fun n k ↦ congrArg (fun M : Matrix.LowerTriangularInf R ↦ M.entry n k) h

/-- Faithful group/monoid homomorphism `RiordanArray R →* Matrix.LowerTriangularInf R`. -/
def toLowerTriangularHom : RiordanArray R →* Matrix.LowerTriangularInf R where
  toFun := toLowerTriangular
  map_one' := toLowerTriangular_one
  map_mul' := toLowerTriangular_mul

@[simp]
theorem toLowerTriangularHom_apply (D : RiordanArray R) :
    toLowerTriangularHom D = D.toLowerTriangular := by
  rfl

/-- Principal `N × N` matrix homomorphism `RiordanArray R →* GL (Fin N) R`. -/
def truncGLHom (N : ℕ) : RiordanArray R →* Matrix.GeneralLinearGroup (Fin N) R :=
  ((Matrix.LowerTriangularInf.truncAlgHom R N).toMonoidHom.comp toLowerTriangularHom).toHomUnits

@[simp]
theorem coe_truncGLHom (N : ℕ) (D : RiordanArray R) :
    (truncGLHom N D : Matrix (Fin N) (Fin N) R) = riordanTrunc N D.d D.h.toPowerSeries := by
  change Matrix.LowerTriangularInf.truncAlgHom R N D.toLowerTriangular = _
  exact truncAlgHom_toLowerTriangular N D

/-- Joint faithfulness of principal `N × N` truncations (`N ≥ 1`) on `RiordanArray R`. -/
theorem forall_riordanTrunc_eq_iff {D₁ D₂ : RiordanArray R} :
    (∀ N ≥ 1, riordanTrunc N D₁.d D₁.h.toPowerSeries = riordanTrunc N D₂.d D₂.h.toPowerSeries) ↔
      D₁ = D₂ := by
  refine ⟨fun h ↦ toLowerTriangular_injective (Matrix.LowerTriangularInf.ext_of_trunc fun N ↦ ?_),
    fun h _ _ ↦ h ▸ rfl⟩
  rcases N with _ | m
  · exact Matrix.ext fun i _ ↦ Fin.elim0 i
  · simpa only [truncAlgHom_toLowerTriangular] using h (m + 1) (Nat.succ_pos m)

/-- Rational bivariate generating function of `D.entry`:
`\mathcal{B}_D(x, y) = d(x) / (1 - y h(x))`. -/
theorem bivGenFun_entry (D : RiordanArray R) :
    bivGenFun D.entry = bivX D.d * Ring.inverse (1 - bivY * bivX D.h.toPowerSeries) := by
  have h : D.entry = riordanCoeff D.d D.h.toPowerSeries :=
    funext fun n ↦ funext fun k ↦ D.entry_eq_riordanCoeff n k
  rw [h, bivGenFun_riordanCoeff]

/-- Rational row-sum generating function of `D.entry`: `d(x) / (1 - h(x))`. -/
theorem rowSumSeries_entry (D : RiordanArray R) :
    rowSumSeries D.entry = D.d * Ring.inverse (1 - D.h.toPowerSeries) := by
  have h : D.entry = riordanCoeff D.d D.h.toPowerSeries :=
    funext fun n ↦ funext fun k ↦ D.entry_eq_riordanCoeff n k
  rw [h, rowSumSeries_riordanCoeff D.d D.h.constantCoeff_toPowerSeries]

/-! ### 2. Normal Complement and Semidirect Product Decomposition -/

/-- The Appell subgroup is normal in `RiordanArray R` (as `hHom.ker`). -/
instance appellSubgroup_normal : (appellSubgroup R).Normal :=
  hHom.normal_ker

/-- The Appell and Lagrange subgroups generate `RiordanArray R`. -/
theorem appellSubgroup_sup_lagrangeSubgroup :
    appellSubgroup R ⊔ lagrangeSubgroup R = ⊤ := by
  rw [eq_top_iff]
  intro D _
  rw [eq_appell_mul_lagrange D]
  exact Subgroup.mul_mem_sup (mem_appellSubgroup_iff.mpr rfl) (mem_lagrangeSubgroup_iff.mpr rfl)

/-- The Lagrange subgroup is a complement to the normal Appell subgroup in `RiordanArray R`. -/
theorem appellSubgroup_isComplement' :
    (appellSubgroup R).IsComplement' (lagrangeSubgroup R) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun D ↦ ?_⟩
  · have hh : b₁.1.h = b₂.1.h := by
      have h1 := congrArg RiordanArray.h h
      simpa only [h_mul, mem_appellSubgroup_iff.mp a₁.2, mem_appellSubgroup_iff.mp a₂.2,
        mul_one] using h1
    have hb : b₁ = b₂ := Subtype.ext (RiordanArray.ext
      ((mem_lagrangeSubgroup_iff.mp b₁.2).trans (mem_lagrangeSubgroup_iff.mp b₂.2).symm) hh)
    subst hb
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  · refine ⟨(⟨⟨D.d, D.isUnit_constantCoeff_d, 1⟩, mem_appellSubgroup_iff.mpr rfl⟩,
      ⟨⟨1, isUnit_one, D.h⟩, mem_lagrangeSubgroup_iff.mpr rfl⟩), (eq_appell_mul_lagrange D).symm⟩

/-- Conjugation action of `(TauCeti.FormalCoordinate R)ᵐᵒᵖ` on `R⟦X⟧ˣ` by substitution. -/
def lagrangeAction : (TauCeti.FormalCoordinate R)ᵐᵒᵖ →* MulAut R⟦X⟧ˣ where
  toFun φ := Units.mapEquiv φ.unop.substAlgEquiv.toRingEquiv
  map_one' := by
    ext u
    simp [TauCeti.FormalCoordinate.substAlgEquiv_one]
  map_mul' φ₁ φ₂ := by
    ext u
    simp [TauCeti.FormalCoordinate.substAlgEquiv_mul]

@[simp]
theorem val_lagrangeAction_apply (φ : (TauCeti.FormalCoordinate R)ᵐᵒᵖ) (u : R⟦X⟧ˣ) :
    ((lagrangeAction φ u : R⟦X⟧ˣ) : R⟦X⟧) = (u : R⟦X⟧).subst φ.unop.toPowerSeries := by
  change (φ.unop.substAlgEquiv : R⟦X⟧ →+* R⟦X⟧) (u : R⟦X⟧) = _
  exact φ.unop.substAlgEquiv_apply (u : R⟦X⟧)

/-- Explicit semidirect product isomorphism
`RiordanArray R ≃* R⟦X⟧ˣ ⋊[lagrangeAction] (TauCeti.FormalCoordinate R)ᵐᵒᵖ`. -/
def equivSemidirectProduct :
    RiordanArray R ≃* R⟦X⟧ˣ ⋊[lagrangeAction] (TauCeti.FormalCoordinate R)ᵐᵒᵖ where
  toFun D := ⟨D.dUnit, .op D.h⟩
  invFun p := ⟨(p.left : R⟦X⟧), isUnit_constantCoeff _ p.left.isUnit, p.right.unop⟩
  left_inv D := by ext1 <;> simp [val_dUnit]
  right_inv p := by ext <;> simp [val_dUnit]
  map_mul' D₁ D₂ := by
    ext
    · simp only [SemidirectProduct.mul_left, Units.val_mul, val_dUnit, val_lagrangeAction_apply,
        MulOpposite.unop_op, d_mul]
    · simp [h_mul]

@[simp]
theorem equivSemidirectProduct_apply_left (D : RiordanArray R) :
    ((equivSemidirectProduct D).left : R⟦X⟧) = D.d :=
  D.val_dUnit

@[simp]
theorem equivSemidirectProduct_apply_right (D : RiordanArray R) :
    (equivSemidirectProduct D).right = .op D.h := by
  rfl

@[simp]
theorem d_equivSemidirectProduct_symm
    (p : R⟦X⟧ˣ ⋊[lagrangeAction] (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    (equivSemidirectProduct.symm p).d = (p.left : R⟦X⟧) := by
  rfl

@[simp]
theorem h_equivSemidirectProduct_symm
    (p : R⟦X⟧ˣ ⋊[lagrangeAction] (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    (equivSemidirectProduct.symm p).h = p.right.unop := by
  rfl

/-! ### 3. Appell and Aerated Appell Constructors and Subgroup -/

/-- Constructing the Appell element `(g, X) : RiordanArray R` from `g ∈ orderSet R 0`. -/
def appell (g : R⟦X⟧) (hg : g ∈ orderSet R 0) : RiordanArray R where
  d := g
  isUnit_constantCoeff_d := mem_orderSet_zero_iff.mp hg
  h := 1

/-- Definitional expansion of `RiordanArray.appell`. -/
theorem appell_def (g : R⟦X⟧) (hg : g ∈ orderSet R 0) :
    appell g hg = ⟨g, mem_orderSet_zero_iff.mp hg, 1⟩ := by
  rfl

@[simp]
theorem d_appell (g : R⟦X⟧) (hg : g ∈ orderSet R 0) : (appell g hg).d = g := by
  rfl

@[simp]
theorem h_appell (g : R⟦X⟧) (hg : g ∈ orderSet R 0) : (appell g hg).h = 1 := by
  rfl

@[simp]
theorem appell_one : appell (1 : R⟦X⟧) one_mem_orderSet_zero = 1 := by
  ext1 <;> rfl

/-- Multiplicativity of `RiordanArray.appell`. -/
theorem appell_mul {g₁ g₂ : R⟦X⟧} (hg₁ : g₁ ∈ orderSet R 0) (hg₂ : g₂ ∈ orderSet R 0) :
    appell g₁ hg₁ * appell g₂ hg₂ = appell (g₁ * g₂) (mul_mem_orderSet hg₁ hg₂) := by
  ext1 <;> simp

/-- Inversion of `RiordanArray.appell`. -/
theorem appell_inv {g : R⟦X⟧} (hg : g ∈ orderSet R 0) :
    (appell g hg)⁻¹ = appell (Ring.inverse g) (ringInverse_mem_orderSet_zero hg) := by
  refine mul_eq_one_iff_inv_eq.mp ?_
  have hu := mem_orderSet_zero_iff_isUnit.mp hg
  rw [appell_mul]
  ext1 <;> simp [Ring.mul_inverse_cancel _ hu]

/-- Every `RiordanArray.appell g hg` belongs to `appellSubgroup R`. -/
theorem appell_mem_appellSubgroup (g : R⟦X⟧) (hg : g ∈ orderSet R 0) :
    appell g hg ∈ appellSubgroup R :=
  mem_appellSubgroup_iff.mpr rfl

/-- The aerated Appell element `(g(X^2), X) : RiordanArray R` associated to `g ∈ orderSet R 0`. -/
def aeratedAppell (g : R⟦X⟧) (hg : g ∈ orderSet R 0) : RiordanArray R where
  d := expand 2 two_ne_zero g
  isUnit_constantCoeff_d := mem_orderSet_zero_iff.mp (expand_two_mem_orderSet_zero_iff.mpr hg)
  h := 1

/-- Definitional expansion of `RiordanArray.aeratedAppell`. -/
theorem aeratedAppell_def (g : R⟦X⟧) (hg : g ∈ orderSet R 0) :
    aeratedAppell g hg =
      ⟨expand 2 two_ne_zero g,
        mem_orderSet_zero_iff.mp (expand_two_mem_orderSet_zero_iff.mpr hg), 1⟩ := by
  rfl

@[simp]
theorem d_aeratedAppell (g : R⟦X⟧) (hg : g ∈ orderSet R 0) :
    (aeratedAppell g hg).d = expand 2 two_ne_zero g := by
  rfl

@[simp]
theorem h_aeratedAppell (g : R⟦X⟧) (hg : g ∈ orderSet R 0) : (aeratedAppell g hg).h = 1 := by
  rfl

@[simp]
theorem aeratedAppell_one : aeratedAppell (1 : R⟦X⟧) one_mem_orderSet_zero = 1 := by
  ext1 <;> simp

/-- Multiplicativity of `RiordanArray.aeratedAppell`. -/
theorem aeratedAppell_mul {g₁ g₂ : R⟦X⟧} (hg₁ : g₁ ∈ orderSet R 0) (hg₂ : g₂ ∈ orderSet R 0) :
    aeratedAppell g₁ hg₁ * aeratedAppell g₂ hg₂ =
      aeratedAppell (g₁ * g₂) (mul_mem_orderSet hg₁ hg₂) := by
  ext1
  · simp [map_mul]
  · simp

/-- Inversion of `RiordanArray.aeratedAppell`. -/
theorem aeratedAppell_inv {g : R⟦X⟧} (hg : g ∈ orderSet R 0) :
    (aeratedAppell g hg)⁻¹ =
      aeratedAppell (Ring.inverse g) (ringInverse_mem_orderSet_zero hg) := by
  refine mul_eq_one_iff_inv_eq.mp ?_
  have hu := mem_orderSet_zero_iff_isUnit.mp hg
  rw [aeratedAppell_mul]
  ext1 <;> simp [Ring.mul_inverse_cancel _ hu]

/-- Even-row, even-column matrix entries of `aeratedAppell g hg`. -/
theorem entry_aeratedAppell_two_mul (g : R⟦X⟧) (hg : g ∈ orderSet R 0) (m j : ℕ) :
    (aeratedAppell g hg).entry (2 * m) (2 * j) = if j ≤ m then coeff (m - j) g else 0 := by
  rw [entry_def, d_aeratedAppell, h_aeratedAppell, TauCeti.FormalCoordinate.toPowerSeries_one,
    mul_comm (expand 2 two_ne_zero g), coeff_X_pow_mul']
  split_ifs with h2 h1
  · rw [show 2 * m - 2 * j = 2 * (m - j) by omega, coeff_expand_mul]
  · omega
  · omega
  · rfl

/-- Odd-row, odd-column matrix entries of `aeratedAppell g hg`. -/
theorem entry_aeratedAppell_two_mul_add_one (g : R⟦X⟧) (hg : g ∈ orderSet R 0) (m j : ℕ) :
    (aeratedAppell g hg).entry (2 * m + 1) (2 * j + 1) =
      if j ≤ m then coeff (m - j) g else 0 := by
  rw [entry_def, d_aeratedAppell, h_aeratedAppell, TauCeti.FormalCoordinate.toPowerSeries_one,
    mul_comm (expand 2 two_ne_zero g), coeff_X_pow_mul']
  split_ifs with h2 h1
  · rw [show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega, coeff_expand_mul]
  · omega
  · omega
  · rfl

/-- Off-parity matrix entries (`Odd (n + k)`) of `aeratedAppell g hg` vanish. -/
theorem entry_aeratedAppell_eq_zero_of_odd_add (g : R⟦X⟧) (hg : g ∈ orderSet R 0) {n k : ℕ}
    (hnk : Odd (n + k)) : (aeratedAppell g hg).entry n k = 0 := by
  rw [entry_def, d_aeratedAppell, h_aeratedAppell, TauCeti.FormalCoordinate.toPowerSeries_one,
    mul_comm (expand 2 two_ne_zero g), coeff_X_pow_mul']
  split_ifs with hkn
  · refine coeff_expand_of_not_dvd 2 two_ne_zero g (fun ⟨m, hm⟩ ↦ ?_)
    have hev : Even (n + k) := even_iff_two_dvd.mpr ⟨m + k, by omega⟩
    exact Nat.not_even_iff_odd.mpr hnk hev
  · rfl

end

/-- The **aerated Appell subgroup** of `RiordanArray R`, consisting of Appell arrays `(d, X)` with
even zeroth column `d.IsEven` (equivalently, `(g(X^2), X)` for `g ∈ R⟦X⟧ˣ`). -/
def aeratedAppellSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanArray R) where
  carrier := {D : RiordanArray R | D.h = 1 ∧ D.d.IsEven}
  one_mem' := ⟨rfl, isEven_one⟩
  mul_mem' {D₁ D₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    refine ⟨by rw [h_mul, h₁.1, h₂.1, mul_one], ?_⟩
    rw [d_mul, h₁.1, TauCeti.FormalCoordinate.toPowerSeries_one, X_subst]
    exact h₁.2.mul h₂.2
  inv_mem' {D} h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    refine ⟨by rw [h_inv, h.1, inv_one], ?_⟩
    rw [d_inv, h.1, inv_one, TauCeti.FormalCoordinate.toPowerSeries_one, X_subst]
    have hinv : (↑(D.dUnit⁻¹) : R⟦X⟧) = Ring.inverse D.d := by
      have hu := isUnit_iff_constantCoeff.mpr D.isUnit_constantCoeff_d
      exact hu.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ hu, ← val_dUnit D, Units.mul_inv])
    rw [hinv]
    exact h.2.ring_inverse

/-- Definitional expansion of `RiordanArray.aeratedAppellSubgroup`. -/
theorem aeratedAppellSubgroup_def (R : Type*) [CommRing R] :
    (aeratedAppellSubgroup R : Set (RiordanArray R)) =
      {D : RiordanArray R | D.h = 1 ∧ D.d.IsEven} := by
  rfl

section

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem mem_aeratedAppellSubgroup_iff {D : RiordanArray R} :
    D ∈ aeratedAppellSubgroup R ↔ D.h = 1 ∧ D.d.IsEven :=
  Iff.rfl

/-- Every `RiordanArray.aeratedAppell g hg` belongs to `aeratedAppellSubgroup R`. -/
theorem aeratedAppell_mem_aeratedAppellSubgroup (g : R⟦X⟧) (hg : g ∈ orderSet R 0) :
    aeratedAppell g hg ∈ aeratedAppellSubgroup R :=
  ⟨rfl, isEven_iff_exists_eq_expand_two.mpr ⟨g, rfl⟩⟩

/-- The aerated Appell subgroup is contained in the Appell subgroup. -/
theorem aeratedAppellSubgroup_le_appellSubgroup :
    aeratedAppellSubgroup R ≤ appellSubgroup R :=
  fun _ hD ↦ mem_appellSubgroup_iff.mpr hD.1

/-- The aerated Appell subgroup is contained in the checkerboard subgroup over any `CommRing R`. -/
theorem aeratedAppellSubgroup_le_checkerboardSubgroup :
    aeratedAppellSubgroup R ≤ checkerboardSubgroup R := by
  intro D hD
  rw [mem_checkerboardSubgroup_iff]
  have hneg : (-X : R⟦X⟧) = (-1 : R) • X := by simp
  refine ⟨?_, ?_⟩
  · ext n
    rw [hneg, ← rescale_eq_subst, coeff_rescale]
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow, one_mul]
    · rw [hD.2 n hn, mul_zero]
  · rw [hD.1, TauCeti.FormalCoordinate.toPowerSeries_one,
      subst_X (.of_constantCoeff_zero' (by simp))]

/-- When `2` is regular in `R`,
`aeratedAppellSubgroup R = appellSubgroup R ⊓ checkerboardSubgroup R`. -/
theorem aeratedAppellSubgroup_eq_appell_inf_checkerboard (h2 : IsRegular (2 : R)) :
    aeratedAppellSubgroup R = appellSubgroup R ⊓ checkerboardSubgroup R := by
  apply le_antisymm (le_inf aeratedAppellSubgroup_le_appellSubgroup
    aeratedAppellSubgroup_le_checkerboardSubgroup)
  intro D hD
  exact ⟨mem_appellSubgroup_iff.mp hD.1,
    fun n hn ↦ (mem_checkerboardSubgroup_iff_coeff h2).mp hD.2 |>.1 n hn⟩

/-- Group isomorphism `R⟦X⟧ˣ ≃* aeratedAppellSubgroup R` sending `u` to `(u(X^2), X)`. -/
def unitsEquivAeratedAppell : R⟦X⟧ˣ ≃* aeratedAppellSubgroup R where
  toFun u := ⟨aeratedAppell (u : R⟦X⟧) (mem_orderSet_zero_iff_isUnit.mpr u.isUnit),
    aeratedAppell_mem_aeratedAppellSubgroup _ _⟩
  invFun D := ((isUnit_iff_constantCoeff (φ := evenBisect D.1.d)).mpr
    (by rw [constantCoeff_evenBisect]; exact D.1.isUnit_constantCoeff_d)).unit
  left_inv u := Units.ext <| by
    simp only [IsUnit.unit_spec, d_aeratedAppell, evenBisect_expand_two]
  right_inv D := Subtype.ext <| by
    ext1
    · simp only [d_aeratedAppell, IsUnit.unit_spec]
      exact (isEven_iff_eq_expand_two_evenBisect.mp (mem_aeratedAppellSubgroup_iff.mp D.2).2).symm
    · exact (mem_aeratedAppellSubgroup_iff.mp D.2).1.symm
  map_mul' u₁ u₂ := Subtype.ext <| by simp [aeratedAppell_mul]

@[simp]
theorem val_coe_unitsEquivAeratedAppell_apply (u : R⟦X⟧ˣ) :
    ((unitsEquivAeratedAppell u : aeratedAppellSubgroup R) : RiordanArray R) =
      aeratedAppell (u : R⟦X⟧) (mem_orderSet_zero_iff_isUnit.mpr u.isUnit) := by
  rfl

@[simp]
theorem val_unitsEquivAeratedAppell_symm_apply (D : aeratedAppellSubgroup R) :
    ((unitsEquivAeratedAppell.symm D : R⟦X⟧ˣ) : R⟦X⟧) = evenBisect D.1.d := by
  exact IsUnit.unit_spec _

end

/-! ### 4. Concrete Integer Witnesses and Separation Benchmarks -/

section Witnesses

/-- `allOnesArray` lies in `appellSubgroup ℤ` but not in `aeratedAppellSubgroup ℤ`, showing
`aeratedAppellSubgroup ℤ < appellSubgroup ℤ`. -/
theorem allOnesArray_not_mem_aeratedAppellSubgroup :
    allOnesArray ∈ appellSubgroup ℤ ∧ allOnesArray ∉ aeratedAppellSubgroup ℤ := by
  refine ⟨allOnesArray_mem_appellSubgroup, fun h ↦ ?_⟩
  have hc := h.2 1 odd_one
  rw [← entry_zero_col, allOnesArray_entry] at hc
  norm_num at hc

/-- The aerated all-ones Appell array `(1 / (1 - X^2), X)` over `ℤ`. -/
def aeratedAllOnesArray : RiordanArray ℤ :=
  aeratedAppell (PowerSeries.mk 1) (mem_orderSet_zero_iff.mpr (by simp))

/-- `aeratedAllOnesArray` belongs to `aeratedAppellSubgroup ℤ`. -/
theorem aeratedAllOnesArray_mem_aeratedAppellSubgroup :
    aeratedAllOnesArray ∈ aeratedAppellSubgroup ℤ :=
  aeratedAppell_mem_aeratedAppellSubgroup _ _

/-- `evenCheckerboardArray` lies in `checkerboardSubgroup ℤ` but not in `aeratedAppellSubgroup ℤ`,
showing `aeratedAppellSubgroup ℤ < checkerboardSubgroup ℤ`. -/
theorem evenCheckerboardArray_not_mem_aeratedAppellSubgroup :
    evenCheckerboardArray ∈ checkerboardSubgroup ℤ ∧
      evenCheckerboardArray ∉ aeratedAppellSubgroup ℤ := by
  refine ⟨evenCheckerboardArray_mem_checkerboardSubgroup, fun h ↦ ?_⟩
  have hc := congrArg (fun φ : TauCeti.FormalCoordinate ℤ ↦ coeff 3 φ.toPowerSeries) h.1
  change coeff 3 (X * PowerSeries.mk fun m ↦ if m % 2 = 0 then (1 : ℤ) else 0) =
    coeff 3 (X : ℤ⟦X⟧) at hc
  rw [coeff_succ_X_mul, coeff_mk, coeff_X] at hc
  norm_num at hc

/-- Explicit entry formula for `aeratedAllOnesArray = (1 / (1 - X^2), X)`: `1` when `k ≤ n` and
`Even (n + k)`, and `0` otherwise. -/
theorem aeratedAllOnesArray_entry (n k : ℕ) :
    aeratedAllOnesArray.entry n k = if k ≤ n ∧ Even (n + k) then 1 else 0 := by
  rcases Nat.even_or_odd (n + k) with he | ho
  · by_cases hkn : k ≤ n
    · rw [ite_eq_left ⟨hkn, he⟩]
      rcases Nat.even_or_odd k with hk | hk
      · obtain ⟨j, rfl⟩ := even_iff_two_dvd.mp hk
        obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
        obtain rfl : n = 2 * (m - j) := by omega
        simpa [aeratedAllOnesArray, entry_aeratedAppell_two_mul] using (by omega : j ≤ m - j)
      · obtain ⟨j, rfl⟩ := hk
        obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
        obtain rfl : n = 2 * (m - j - 1) + 1 := by omega
        simpa [aeratedAllOnesArray, entry_aeratedAppell_two_mul_add_one] using
          (by omega : j ≤ m - j - 1)
    · rw [ite_eq_right fun h ↦ hkn h.1]
      exact entry_eq_zero_of_lt (not_le.mp hkn)
  · rw [ite_eq_right fun h ↦ Nat.not_even_iff_odd.mpr ho h.2]
    exact entry_aeratedAppell_eq_zero_of_odd_add _ _ ho

/-- The semidirect conjugation action of `pascalArray.h` on `allOnesArray.dUnit` is nontrivial:
`lagrangeAction (.op pascalArray.h)` does not fix `(1 / (1 - X))` in `ℤ⟦X⟧ˣ`. -/
theorem lagrangeAction_pascalArray_allOnes_ne :
    lagrangeAction (.op pascalArray.h) allOnesArray.dUnit ≠ allOnesArray.dUnit := by
  intro h
  have hc := congrArg (fun u : ℤ⟦X⟧ˣ ↦ coeff 2 (u : ℤ⟦X⟧)) h
  rw [val_lagrangeAction_apply, MulOpposite.unop_op, val_dUnit] at hc
  change coeff 2 ((invOneSubPow ℤ 1 : ℤ⟦X⟧).subst pascalArray.h.toPowerSeries) =
    coeff 2 (invOneSubPow ℤ 1 : ℤ⟦X⟧) at hc
  have h1 : coeff 2 (invOneSubPow ℤ 1 : ℤ⟦X⟧) = 1 := by
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one, coeff_mk]
    norm_num
  have h2 : coeff 2 ((invOneSubPow ℤ 1 : ℤ⟦X⟧).subst pascalArray.h.toPowerSeries) = 2 := by
    rw [coeff_subst_eq_sum_range _ pascalArray.h.constantCoeff_toPowerSeries 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one, coeff_mk,
      Nat.sub_self, zero_add, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte, smul_zero, pow_one, toPowerSeries_h_pascalArray,
      zero_add]
    have hcoeff1 : coeff 2 (X * PowerSeries.mk fun _ : ℕ ↦ (1 : ℤ)) = 1 := by
      change coeff (1 + 1) (X * PowerSeries.mk fun _ : ℕ ↦ (1 : ℤ)) = 1
      rw [coeff_succ_X_mul, coeff_mk]
    have hcoeff2 : coeff 2 ((X * PowerSeries.mk fun _ : ℕ ↦ (1 : ℤ)) ^ 2) = 1 := by
      rw [mul_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply, map_pow]
      simp
    simp only [smul_eq_mul, one_mul] at *
    rw [hcoeff1, hcoeff2]
    norm_num
  rw [h1, h2] at hc
  norm_num at hc

end Witnesses

end RiordanArray

end
