module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.FieldTheory.KummerPolynomial
public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.KleinQuartic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.SerreDuality
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic

import TauCeti.AlgebraicGeometry.Curves.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.HighDegree
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-!
# Speciality, Clifford's Theorem, Serre Duality Symmetry, and High-Degree Positivity on Curves

This module develops cohomological speciality predicates, the Clifford index, the
Noether–Stichtenoth dimension subadditivity inequality, Clifford's theorem, Serre duality symmetry,
canonical and trivial recognition by degree, high-degree nonspeciality, and curve witnesses:

* **Cohomological dimensions, speciality predicates, and Clifford indices**:
  `InvertibleSheaf.h0`, `InvertibleSheaf.h1`, `InvertibleSheaf.IsEffective`,
  `InvertibleSheaf.IsSpecial`, `InvertibleSheaf.IsNonspecial`, `InvertibleSheaf.IsCliffordSpecial`,
  `InvertibleSheaf.IsCliffordContributing`, `InvertibleSheaf.cliffordIndex`, and
  `SchemeWeilDivisor.cliffordIndex`.
* **Dimension subadditivity, Clifford's inequality, and Serre duality invariance**:
  `SchemeWeilDivisor.finrank_cohomology_zero_add_le_one_add`,
  `InvertibleSheaf.h0_add_h0_le_one_add_h0_tensorProduct`,
  `InvertibleSheaf.two_mul_h0_le_eulerDegree_add_two`, `InvertibleSheaf.cliffordIndex_nonneg`, and
  `InvertibleSheaf.cliffordIndex_tensorProduct_dual`.
* **Degree positivity, canonical recognition, and high-degree nonspeciality**:
  `InvertibleSheaf.IsEffective.eulerDegree_eq_zero_iff`,
  `InvertibleSheaf.IsSpecial.eulerDegree_eq_two_mul_genus_sub_two_iff`,
  `InvertibleSheaf.isNonspecial_of_two_mul_genus_sub_two_lt_eulerDegree`, and
  `InvertibleSheaf.h0_eq_eulerDegree_add_one_sub_genus`.
* **Projective-line, Klein-quartic, and hyperelliptic speciality witnesses**:
  nontrivial witnesses over `ℚ` on `projectiveLine ℚ`, the Klein quartic, and the genus-`3`
  hyperelliptic curve $y^2 = x^7 - 1$ over $\mathbb{Q}(x)$.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.h0`, `TauCeti.AlgebraicGeometry.InvertibleSheaf.h1`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.cliffordIndex`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.cliffordIndex`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsEffective`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsSpecial`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsNonspecial`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsCliffordSpecial`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsCliffordContributing`.
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finrank_cohomology_zero_add_le_one_add`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.h0_add_h0_le_one_add_h0_tensorProduct`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.two_mul_h0_le_eulerDegree_add_two`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.cliffordIndex_nonneg`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.cliffordIndex_tensorProduct_dual`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsEffective.eulerDegree_eq_zero_iff`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsSpecial.eulerDegree_eq_two_mul_genus_sub_two_iff`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.h0_eq_eulerDegree_add_one_sub_genus`,
  `TauCeti.AlgebraicGeometry.HyperellipticSeptic`,
  `TauCeti.AlgebraicGeometry.hyperellipticSepticCurve`,
  `TauCeti.AlgebraicGeometry.hyperellipticSepticPencilSheaf`,
  `TauCeti.AlgebraicGeometry.isCliffordContributing_hyperellipticSepticPencilSheaf_rat`.
-/

@[expose] public section

open CategoryTheory Order Polynomial _root_.AlgebraicGeometry
open scoped IntermediateField
universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Cohomological dimensions, speciality predicates, and the Clifford index -/

namespace InvertibleSheaf

section GeneralScheme
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
/-- The zeroth cohomological dimension $h^0_k(X, L) := \dim_k H^0(X, L) \in \mathbb{N}$ of an
invertible sheaf `L` on `X`. On a regular proper curve over `k`,
`instFiniteDimensionalCohomology` proves $H^0(X, L)$ is finite-dimensional over `k`, guarding
against the infinite-dimensional `0` default of `Module.finrank`. -/
noncomputable def h0 (L : InvertibleSheaf X) : ℕ :=
  Module.finrank k (Scheme.Modules.Cohomology L.obj 0)

/-- Unfolding identity for `InvertibleSheaf.h0`. -/
theorem h0_def (L : InvertibleSheaf X) :
    L.h0 k = Module.finrank k (Scheme.Modules.Cohomology L.obj 0) := rfl

/-- The first cohomological dimension $h^1_k(X, L) := \dim_k H^1(X, L) \in \mathbb{N}$ of an
invertible sheaf `L` on `X`. On a regular proper curve over `k`,
`instFiniteDimensionalCohomology` proves $H^1(X, L)$ is finite-dimensional over `k`. -/
noncomputable def h1 (L : InvertibleSheaf X) : ℕ :=
  Module.finrank k (Scheme.Modules.Cohomology L.obj 1)

/-- Unfolding identity for `InvertibleSheaf.h1`. -/
theorem h1_def (L : InvertibleSheaf X) :
    L.h1 k = Module.finrank k (Scheme.Modules.Cohomology L.obj 1) := rfl

/-- An invertible sheaf `L` on `X` is **effective** over `k` if $h^0_k(X, L) > 0$. -/
def IsEffective (L : InvertibleSheaf X) : Prop := 0 < L.h0 k

/-- Propositional unfolding identity for `InvertibleSheaf.IsEffective`. -/
theorem isEffective_def (L : InvertibleSheaf X) : L.IsEffective k = (0 < L.h0 k) := rfl

/-- Characterization of `InvertibleSheaf.IsEffective` as $0 < h^0_k(X, L)$. -/
@[simp, grind =]
theorem isEffective_iff {L : InvertibleSheaf X} : L.IsEffective k ↔ 0 < L.h0 k := Iff.rfl

/-- An invertible sheaf `L` on `X` is **special** over `k` if $h^1_k(X, L) > 0$. -/
def IsSpecial (L : InvertibleSheaf X) : Prop := 0 < L.h1 k

/-- Propositional unfolding identity for `InvertibleSheaf.IsSpecial`. -/
theorem isSpecial_def (L : InvertibleSheaf X) : L.IsSpecial k = (0 < L.h1 k) := rfl

/-- Characterization of `InvertibleSheaf.IsSpecial` as $0 < h^1_k(X, L)$. -/
@[simp, grind =]
theorem isSpecial_iff {L : InvertibleSheaf X} : L.IsSpecial k ↔ 0 < L.h1 k := Iff.rfl

/-- An invertible sheaf `L` on `X` is **nonspecial** over `k` if $h^1_k(X, L) = 0$. -/
def IsNonspecial (L : InvertibleSheaf X) : Prop := L.h1 k = 0

/-- Propositional unfolding identity for `InvertibleSheaf.IsNonspecial`. -/
theorem isNonspecial_def (L : InvertibleSheaf X) : L.IsNonspecial k = (L.h1 k = 0) := rfl

/-- Characterization of `InvertibleSheaf.IsNonspecial` as $h^1_k(X, L) = 0$. -/
@[simp, grind =]
theorem isNonspecial_iff {L : InvertibleSheaf X} : L.IsNonspecial k ↔ L.h1 k = 0 := Iff.rfl

/-- An invertible sheaf `L` on `X` is **Clifford-special** over `k` if $h^0_k(X, L) > 0$ and
$h^1_k(X, L) > 0$. -/
def IsCliffordSpecial (L : InvertibleSheaf X) : Prop := 0 < L.h0 k ∧ 0 < L.h1 k

/-- Propositional unfolding identity for `InvertibleSheaf.IsCliffordSpecial`. -/
theorem isCliffordSpecial_def (L : InvertibleSheaf X) :
    L.IsCliffordSpecial k = (0 < L.h0 k ∧ 0 < L.h1 k) := rfl

/-- Characterization of `InvertibleSheaf.IsCliffordSpecial` as
$0 < h^0_k(X, L) \wedge 0 < h^1_k(X, L)$. -/
@[simp, grind =]
theorem isCliffordSpecial_iff {L : InvertibleSheaf X} :
    L.IsCliffordSpecial k ↔ 0 < L.h0 k ∧ 0 < L.h1 k := Iff.rfl

/-- An invertible sheaf `L` on `X` is **Clifford-contributing** over `k` if $h^0_k(X, L) \ge 2$
and $h^1_k(X, L) \ge 2$. -/
def IsCliffordContributing (L : InvertibleSheaf X) : Prop := 2 ≤ L.h0 k ∧ 2 ≤ L.h1 k

/-- Propositional unfolding identity for `InvertibleSheaf.IsCliffordContributing`. -/
theorem isCliffordContributing_def (L : InvertibleSheaf X) :
    L.IsCliffordContributing k = (2 ≤ L.h0 k ∧ 2 ≤ L.h1 k) := rfl

/-- Characterization of `InvertibleSheaf.IsCliffordContributing` as
$2 \le h^0_k(X, L) \wedge 2 \le h^1_k(X, L)$. -/
@[simp, grind =]
theorem isCliffordContributing_iff {L : InvertibleSheaf X} :
    L.IsCliffordContributing k ↔ 2 ≤ L.h0 k ∧ 2 ≤ L.h1 k := Iff.rfl

/-- The **Clifford index** $\mathrm{cliff}_k(L) := \deg_k(L) - 2(h^0_k(X, L) - 1) \in \mathbb{Z}$
of `L` on `X`, subtracting `1` in `ℤ` without natural-number truncation. -/
noncomputable def cliffordIndex (L : InvertibleSheaf X) : ℤ :=
  L.eulerDegree k - 2 * ((L.h0 k : ℤ) - 1)

/-- Unfolding identity for `InvertibleSheaf.cliffordIndex`. -/
theorem cliffordIndex_def (L : InvertibleSheaf X) :
    L.cliffordIndex k = L.eulerDegree k - 2 * ((L.h0 k : ℤ) - 1) := rfl
variable {k}
/-- Isomorphism invariance of `h0` across `L.obj ≅ M.obj`. -/
theorem h0_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) : L.h0 k = M.h0 k :=
  Scheme.Modules.finrank_cohomology_congr k e 0

/-- Isomorphism invariance of `h1` across `L.obj ≅ M.obj`. -/
theorem h1_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) : L.h1 k = M.h1 k :=
  Scheme.Modules.finrank_cohomology_congr k e 1

/-- Isomorphism invariance of `cliffordIndex` across `L.obj ≅ M.obj`. -/
theorem cliffordIndex_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.cliffordIndex k = M.cliffordIndex k := by
  rw [cliffordIndex_def, cliffordIndex_def, eulerDegree_congr k e, h0_congr e]

/-- Isomorphism invariance of `IsEffective` across `L.obj ≅ M.obj`. -/
theorem isEffective_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.IsEffective k ↔ M.IsEffective k := by rw [isEffective_iff, isEffective_iff, h0_congr e]

/-- Isomorphism invariance of `IsSpecial` across `L.obj ≅ M.obj`. -/
theorem isSpecial_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.IsSpecial k ↔ M.IsSpecial k := by rw [isSpecial_iff, isSpecial_iff, h1_congr e]

/-- Isomorphism invariance of `IsNonspecial` across `L.obj ≅ M.obj`. -/
theorem isNonspecial_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.IsNonspecial k ↔ M.IsNonspecial k := by rw [isNonspecial_iff, isNonspecial_iff, h1_congr e]

/-- Isomorphism invariance of `IsCliffordSpecial` across `L.obj ≅ M.obj`. -/
theorem isCliffordSpecial_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.IsCliffordSpecial k ↔ M.IsCliffordSpecial k := by
  rw [isCliffordSpecial_iff, isCliffordSpecial_iff, h0_congr e, h1_congr e]

/-- Isomorphism invariance of `IsCliffordContributing` across `L.obj ≅ M.obj`. -/
theorem isCliffordContributing_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.IsCliffordContributing k ↔ M.IsCliffordContributing k := by
  rw [isCliffordContributing_iff, isCliffordContributing_iff, h0_congr e, h1_congr e]

/-- `L` is nonspecial over `k` if and only if it is not special over `k`. -/
theorem isNonspecial_iff_not_isSpecial {L : InvertibleSheaf X} :
    L.IsNonspecial k ↔ ¬ L.IsSpecial k := by rw [isNonspecial_iff, isSpecial_iff]; omega

/-- `L` is Clifford-special over `k` if and only if it is both effective and special. -/
theorem isCliffordSpecial_iff_isEffective_and_isSpecial {L : InvertibleSheaf X} :
    L.IsCliffordSpecial k ↔ L.IsEffective k ∧ L.IsSpecial k := Iff.rfl

/-- Every Clifford-special invertible sheaf is effective. -/
theorem IsCliffordSpecial.isEffective {L : InvertibleSheaf X} (hL : L.IsCliffordSpecial k) :
    L.IsEffective k := hL.1

/-- Every Clifford-special invertible sheaf is special. -/
theorem IsCliffordSpecial.isSpecial {L : InvertibleSheaf X} (hL : L.IsCliffordSpecial k) :
    L.IsSpecial k := hL.2

/-- Every Clifford-contributing invertible sheaf is Clifford-special. -/
theorem IsCliffordContributing.isCliffordSpecial {L : InvertibleSheaf X}
    (hL : L.IsCliffordContributing k) : L.IsCliffordSpecial k :=
  ⟨Nat.lt_of_lt_of_le Nat.zero_lt_two hL.1, Nat.lt_of_lt_of_le Nat.zero_lt_two hL.2⟩

/-- When $H^1(X, \mathcal{O}_X)$ is finite-dimensional over `k`, `(trivial X).h1 k = X.genus k`. -/
@[simp, grind =]
theorem h1_trivial [FiniteDimensional k (Scheme.Modules.Cohomology (trivial X).obj 1)] :
    (trivial X).h1 k = X.genus k := by rw [h1_def, Scheme.genus_def]

end GeneralScheme

end InvertibleSheaf

namespace SchemeWeilDivisor
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsLocallyNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
/-- The **divisor Clifford index**
$\mathrm{cliff}_k(D) := \deg_k(D) - 2(h^0_k(X, \mathcal{O}_X(D)) - 1) \in \mathbb{Z}$ of a Weil
divisor `D` on a locally Noetherian integral scheme `X` over `Spec k` regular in codimension one. -/
noncomputable def cliffordIndex (D : SchemeWeilDivisor X) : ℤ :=
  relativeDegree (X ↘ Spec (.of k)) D -
    2 * ((Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) : ℤ) - 1)

/-- Unfolding identity for `SchemeWeilDivisor.cliffordIndex`. -/
theorem cliffordIndex_def (D : SchemeWeilDivisor X) : cliffordIndex k D =
    relativeDegree (X ↘ Spec (.of k)) D -
      2 * ((Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) : ℤ) - 1) := rfl

end SchemeWeilDivisor

/-! ### Regular proper curve finiteness, divisor compatibility, and Clifford's theorem -/
private theorem nontrivial_of_isCurveOver (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsCurveOver k] : Nontrivial X := by
  by_contra hsub
  have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hsub
  have hle : ⨆ y : X, (Order.coheight y : WithBot ℕ∞) ≤ 0 :=
    iSup_le fun y ↦ by
      rw [Subsingleton.elim y (genericPoint X),
        Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint]; rfl
  rw [← TauCeti.topologicalKrullDim_eq_iSup_coheight,
    Scheme.IsCurveOver.topologicalKrullDim_eq_one k] at hle
  exact absurd hle (by decide)

section RegularProperCurve
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
private lemma relativeDimensionLE_of_isCurveOver : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
  (relativeDimensionLE_iff_of_field (d := 1) (X ↘ Spec (.of k))).mpr
    (by rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k]; exact le_rfl)
variable [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

namespace InvertibleSheaf
/-- On a regular proper curve over `k`, every cohomology group $H^n(X, L)$ of an invertible sheaf
`L` is finite-dimensional over `k` (`finiteDimensional_cohomology_of_isCurveOver`), guarding
`L.h0 k`, `L.h1 k`, and `X.genus k` against infinite-dimensional `Module.finrank` defaults. -/
instance instFiniteDimensionalCohomology (L : InvertibleSheaf X) (n : ℕ) :
    FiniteDimensional k (Scheme.Modules.Cohomology L.obj n) :=
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let F : _root_.SheafOfModules X.ringCatSheaf := L.obj
  have : L.obj.IsFiniteType := inferInstanceAs F.IsFiniteType
  Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k L.obj n

variable (k) in
/-- Explicit theorem alias for `instFiniteDimensionalCohomology`. -/
theorem finiteDimensional_cohomology (L : InvertibleSheaf X) (n : ℕ) :
    FiniteDimensional k (Scheme.Modules.Cohomology L.obj n) := inferInstance

/-- On a regular proper curve over `k`, `H^0(X, L)` is nontrivial iff `L` is effective. -/
theorem nontrivial_cohomology_zero_iff_isEffective {L : InvertibleSheaf X} :
    Nontrivial (Scheme.Modules.Cohomology L.obj 0) ↔ L.IsEffective k := by
  rw [isEffective_iff, h0_def, Module.finrank_pos_iff]

/-- On a regular proper curve over `k`, `L` is effective iff `Γ(L.obj, ⊤)` has a nonzero section. -/
theorem isEffective_iff_exists_section_ne_zero {L : InvertibleSheaf X} :
    L.IsEffective k ↔ ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  rw [← nontrivial_cohomology_zero_iff_isEffective,
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X L.obj).toEquiv.nontrivial_congr,
    nontrivial_iff_exists_ne 0]

/-- On a regular proper curve over `k`, `H^0(X, L)` is subsingleton iff `L.h0 k = 0`. -/
theorem subsingleton_cohomology_zero_iff_h0_eq_zero {L : InvertibleSheaf X} :
    Subsingleton (Scheme.Modules.Cohomology L.obj 0) ↔ L.h0 k = 0 := by
  rw [h0_def, Module.finrank_zero_iff]

/-- On a regular proper curve over `k`, `H^1(X, L)` is subsingleton iff `L` is nonspecial. -/
theorem subsingleton_cohomology_one_iff_isNonspecial {L : InvertibleSheaf X} :
    Subsingleton (Scheme.Modules.Cohomology L.obj 1) ↔ L.IsNonspecial k := by
  rw [isNonspecial_iff, h1_def, Module.finrank_zero_iff]

end InvertibleSheaf

namespace SchemeWeilDivisor
/-- Compatibility between the invertible-sheaf Clifford index and the divisor Clifford index on a
regular proper curve: $\mathrm{cliff}_k(\mathcal{O}_X(D)) = \mathrm{cliff}_k(D)$. -/
theorem cliffordIndex_toInvertibleSheaf [IsNoetherian X] (D : SchemeWeilDivisor X) :
    (toInvertibleSheaf (Scheme.IsCurveOver.coheight_le_one (k := k)) D).cliffordIndex k =
      cliffordIndex k D := by
  have hobj := eqToIso (toInvertibleSheaf_obj (Scheme.IsCurveOver.coheight_le_one (k := k)) D)
  rw [InvertibleSheaf.cliffordIndex_def, cliffordIndex_def,
    InvertibleSheaf.eulerDegree_eq_relativeDegree k
      (Scheme.IsCurveOver.coheight_le_one (k := k)) hobj,
    InvertibleSheaf.h0_def, Scheme.Modules.finrank_cohomology_congr k hobj 0]

/-- **Noether–Stichtenoth dimension inequality on curves**: on a regular proper curve `X` over `k`
with `k` integrally closed in `k(X)`, for any Weil divisors `A, B` with
$h^0_k(X, \mathcal{O}_X(A)) > 0$ and $h^0_k(X, \mathcal{O}_X(B)) > 0$,
$h^0_k(X, \mathcal{O}_X(A)) + h^0_k(X, \mathcal{O}_X(B)) \le 1 +
h^0_k(X, \mathcal{O}_X(A + B))$. -/
theorem finrank_cohomology_zero_add_le_one_add [IsLocallyNoetherian X]
    (hk : IsIntegrallyClosedIn k X.functionField) {A B : SchemeWeilDivisor X}
    (hA : 0 < Module.finrank k (Scheme.Modules.Cohomology (sheaf A) 0))
    (hB : 0 < Module.finrank k (Scheme.Modules.Cohomology (sheaf B) 0)) :
    Module.finrank k (Scheme.Modules.Cohomology (sheaf A) 0) +
        Module.finrank k (Scheme.Modules.Cohomology (sheaf B) 0) ≤
      1 + Module.finrank k (Scheme.Modules.Cohomology (sheaf (A + B)) 0) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := Scheme.IsCurveOver.valuativeCriterion_existence k X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
  rw [finrank_cohomology_zero_sheaf_eq_dim hex hdim] at hA hB ⊢
  rw [finrank_cohomology_zero_sheaf_eq_dim hex hdim,
    finrank_cohomology_zero_sheaf_eq_dim hex hdim, map_add]
  exact Divisor.dim_add_dim_le_one_add_dim_add hF hk hA hB

/-- **Clifford's theorem for Weil divisors on a curve**: for `0 ≤ deg_k(D) ≤ 2g - 2`,
$2 h^0_k(X, \mathcal{O}_X(D)) \le \deg_k(D) + 2$. -/
theorem two_mul_finrank_cohomology_zero_le_degree_add_two [IsLocallyNoetherian X]
    (hk : IsIntegrallyClosedIn k X.functionField) {D : SchemeWeilDivisor X}
    (hD0 : 0 ≤ relativeDegree (X ↘ Spec (.of k)) D)
    (hD2g : relativeDegree (X ↘ Spec (.of k)) D ≤ 2 * (X.genus k : ℤ) - 2) :
    2 * (Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) : ℤ) ≤
      relativeDegree (X ↘ Spec (.of k)) D + 2 := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := Scheme.IsCurveOver.valuativeCriterion_existence k X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
  have hgen : X.genus k = genus k X.functionField := genus_eq_genus_functionField hex hdim hF hk
  rw [finrank_cohomology_zero_sheaf_eq_dim hex hdim, ← degree_equivFunctionFieldDivisor hex hdim]
  refine Divisor.two_mul_dim_le_degree_add_two hF hk ?_ ?_
  · rwa [degree_equivFunctionFieldDivisor hex hdim]
  · rwa [degree_equivFunctionFieldDivisor hex hdim, ← hgen]

/-- **Nonnegativity of the divisor Clifford index**: for `0 ≤ deg_k(D) ≤ 2g - 2`,
$0 \le \mathrm{cliff}_k(D)$. -/
theorem cliffordIndex_nonneg [IsLocallyNoetherian X] (hk : IsIntegrallyClosedIn k X.functionField)
    {D : SchemeWeilDivisor X} (hD0 : 0 ≤ relativeDegree (X ↘ Spec (.of k)) D)
    (hD2g : relativeDegree (X ↘ Spec (.of k)) D ≤ 2 * (X.genus k : ℤ) - 2) :
    0 ≤ cliffordIndex k D := by
  have h := two_mul_finrank_cohomology_zero_le_degree_add_two hk hD0 hD2g
  rw [cliffordIndex_def]; omega

end SchemeWeilDivisor

namespace InvertibleSheaf
/-- The canonical invertible sheaf of Weil differentials on a regular proper curve `X` over `k`
when `k` is integrally closed in `k(X)`. -/
noncomputable def curveCanonicalBundle (hk : IsIntegrallyClosedIn k X.functionField) :
    InvertibleSheaf X :=
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  canonicalBundle
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.isFunctionField (k := k)) hk

/-- Unfolding identity for `InvertibleSheaf.curveCanonicalBundle`. -/
theorem curveCanonicalBundle_def (hk : IsIntegrallyClosedIn k X.functionField) :
    have := Scheme.IsCurveOver.isNoetherian k X
    have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
    curveCanonicalBundle hk = canonicalBundle (Scheme.IsCurveOver.valuativeCriterion_existence k X)
      (Scheme.IsCurveOver.coheight_le_one (k := k))
      (Scheme.IsCurveOver.isFunctionField (k := k)) hk := rfl

/-- **Noether–Stichtenoth dimension inequality for line bundles**: on a regular proper curve `X`
over `k` with `k` integrally closed in `k(X)`, if `L` and `M` are effective invertible sheaves,
then $h^0_k(X, L) + h^0_k(X, M) \le 1 + h^0_k(X, L \otimes M)$. -/
theorem h0_add_h0_le_one_add_h0_tensorProduct (hk : IsIntegrallyClosedIn k X.functionField)
    {L M : InvertibleSheaf X} (hL : L.IsEffective k) (hM : M.IsEffective k) :
    L.h0 k + M.h0 k ≤ 1 + (tensorProduct L M).h0 k := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  obtain ⟨A, ⟨eA⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim L
  obtain ⟨B, ⟨eB⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim M
  have hAB : LineBundleClass.mk (tensorProduct L M) =
      SchemeWeilDivisor.toLineBundleClass hdim (A + B) := by
    rw [LineBundleClass.mk_tensorProduct, SchemeWeilDivisor.toLineBundleClass_add,
      (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hdim).mpr
        ⟨eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim A) ≪≫ eA.symm⟩,
      (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hdim).mpr
        ⟨eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim B) ≪≫ eB.symm⟩]
  obtain ⟨eAB⟩ := (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hdim).mp hAB.symm
  have hL0 : L.h0 k = Module.finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf A) 0) :=
    Scheme.Modules.finrank_cohomology_congr k eA 0
  have hM0 : M.h0 k = Module.finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf B) 0) :=
    Scheme.Modules.finrank_cohomology_congr k eB 0
  have hLM0 : (tensorProduct L M).h0 k =
      Module.finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf (A + B)) 0) :=
    (Scheme.Modules.finrank_cohomology_congr k eAB.symm 0).trans
      (Scheme.Modules.finrank_cohomology_congr k
        (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim (A + B))) 0)
  rw [isEffective_iff, hL0] at hL; rw [isEffective_iff, hM0] at hM; rw [hL0, hM0, hLM0]
  exact SchemeWeilDivisor.finrank_cohomology_zero_add_le_one_add hk hL hM

/-- **Clifford's inequality for invertible sheaves**: on a regular proper curve `X` over `k` with
`k` integrally closed in `k(X)`, every invertible sheaf `L` with $0 \le \deg_k(L) \le 2g - 2$
satisfies $2 h^0_k(X, L) \le \deg_k(L) + 2$. -/
theorem two_mul_h0_le_eulerDegree_add_two (hk : IsIntegrallyClosedIn k X.functionField)
    {L : InvertibleSheaf X} (h0_deg : 0 ≤ L.eulerDegree k)
    (h2g : L.eulerDegree k ≤ 2 * (X.genus k : ℤ) - 2) :
    2 * (L.h0 k : ℤ) ≤ L.eulerDegree k + 2 := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  obtain ⟨D, ⟨eD⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim L
  have hdeg : L.eulerDegree k = SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k)) D :=
    eulerDegree_eq_relativeDegree k hdim eD
  rw [h0_def, Scheme.Modules.finrank_cohomology_congr k eD 0, hdeg]
  exact SchemeWeilDivisor.two_mul_finrank_cohomology_zero_le_degree_add_two hk
    (hdeg ▸ h0_deg) (hdeg ▸ h2g)

/-- **Nonnegativity of the Clifford index**: on a regular proper curve `X` over `k` with `k`
integrally closed in `k(X)`, every invertible sheaf `L` with $0 \le \deg_k(L) \le 2g - 2$ has
$0 \le \mathrm{cliff}_k(L)$. -/
theorem cliffordIndex_nonneg (hk : IsIntegrallyClosedIn k X.functionField)
    {L : InvertibleSheaf X} (h0_deg : 0 ≤ L.eulerDegree k)
    (h2g : L.eulerDegree k ≤ 2 * (X.genus k : ℤ) - 2) :
    0 ≤ L.cliffordIndex k := by
  have h := two_mul_h0_le_eulerDegree_add_two hk h0_deg h2g
  rw [cliffordIndex_def]; omega

/-! ### Degree bounds, Serre duality symmetry, and high-degree nonspeciality -/
/-- On a regular proper curve over `k` with `k` integrally closed in `k(X)`, the trivial bundle
has `h^0_k(X, 𝒪_X) = 1`. -/
theorem h0_trivial_of_isIntegrallyClosedIn (hk : IsIntegrallyClosedIn k X.functionField) :
    (trivial X).h0 k = 1 := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  rw [h0_def]
  exact SchemeWeilDivisor.finrank_cohomology_zero_trivial_eq_one_of_isIntegrallyClosedIn
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.isFunctionField (k := k)) hk

/-- On a regular proper curve over `k` with `k` integrally closed in `k(X)`, the trivial bundle
has Clifford index `0`. -/
theorem cliffordIndex_trivial_of_isIntegrallyClosedIn
    (hk : IsIntegrallyClosedIn k X.functionField) :
    (trivial X).cliffordIndex k = 0 := by
  rw [cliffordIndex_def, eulerDegree_trivial, h0_trivial_of_isIntegrallyClosedIn hk]; ring

/-- **Riemann–Roch in `(h0, h1)` form** on a regular proper curve over `k` with `k` integrally
closed in `k(X)`: $h^0_k(X, L) - h^1_k(X, L) = \deg_k(L) + 1 - g$. -/
theorem h0_sub_h1_eq_eulerDegree_add_one_sub_genus
    (hk : IsIntegrallyClosedIn k X.functionField) (L : InvertibleSheaf X) :
    (L.h0 k : ℤ) - L.h1 k = L.eulerDegree k + 1 - X.genus k := by
  have h := eulerDegree_eq_finrank_sub k L
  rw [← h0_def, ← h1_def, ← h0_def, ← Scheme.genus_def,
    h0_trivial_of_isIntegrallyClosedIn hk] at h
  push_cast at h; linarith

/-- Any invertible sheaf `L` representing `[L] = 1` in `LineBundleClass X` satisfies `L.h0 k = 1`
when `k` is integrally closed in `k(X)`. -/
theorem h0_eq_one_of_mk_eq_one (hk : IsIntegrallyClosedIn k X.functionField)
    {L : InvertibleSheaf X} (hL : LineBundleClass.mk L = 1) : L.h0 k = 1 := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (hL.trans LineBundleClass.mk_trivial.symm)
  rw [h0_congr e, h0_trivial_of_isIntegrallyClosedIn hk]

/-- **Effective degree bound**: if `L` is effective ($h^0_k(X, L) > 0$), then $\deg_k(L) \ge 0$. -/
theorem IsEffective.eulerDegree_nonneg {L : InvertibleSheaf X} (hL : L.IsEffective k) :
    0 ≤ L.eulerDegree k := by
  have := relativeDimensionLE_of_isCurveOver (k := k) (X := X)
  obtain ⟨s, hs⟩ := isEffective_iff_exists_section_ne_zero.mp hL
  exact eulerDegree_nonneg_of_ne_zero k L s hs

/-- **Triviality recognition at degree zero**: if `L` is effective ($h^0_k(X, L) > 0$), then
$\deg_k(L) = 0$ if and only if $[L] = 1$ in `LineBundleClass X`. -/
theorem IsEffective.eulerDegree_eq_zero_iff {L : InvertibleSheaf X} (hL : L.IsEffective k) :
    L.eulerDegree k = 0 ↔ LineBundleClass.mk L = 1 := by
  have := relativeDimensionLE_of_isCurveOver (k := k) (X := X)
  obtain ⟨s, hs⟩ := isEffective_iff_exists_section_ne_zero.mp hL
  exact eulerDegree_eq_zero_iff_of_ne_zero k L s hs

/-- **Negative-degree vanishing**: if $\deg_k(L) < 0$, then `L` is not effective. -/
theorem not_isEffective_of_eulerDegree_neg {L : InvertibleSheaf X} (hdeg : L.eulerDegree k < 0) :
    ¬ L.IsEffective k := fun hL ↦ (not_le_of_gt hdeg) hL.eulerDegree_nonneg

/-- **Negative-degree vanishing of `h0`**: if $\deg_k(L) < 0$, then $h^0_k(X, L) = 0$. -/
theorem h0_eq_zero_of_eulerDegree_neg {L : InvertibleSheaf X} (hdeg : L.eulerDegree k < 0) :
    L.h0 k = 0 := by
  have hnot := not_isEffective_of_eulerDegree_neg hdeg
  rw [isEffective_iff] at hnot; omega

/-- **Negative-degree vanishing of `H⁰`**: if $\deg_k(L) < 0$, then `H^0(X, L)` is subsingleton. -/
theorem subsingleton_cohomology_zero_of_eulerDegree_neg {L : InvertibleSheaf X}
    (hdeg : L.eulerDegree k < 0) :
    Subsingleton (Scheme.Modules.Cohomology L.obj 0) :=
  subsingleton_cohomology_zero_iff_h0_eq_zero.mpr (h0_eq_zero_of_eulerDegree_neg hdeg)

/-- **Serre duality for `h0` of the residual bundle**: for any representative `ω` of the canonical
line-bundle class, $h^0_k(X, \omega \otimes L^\vee) = h^1_k(X, L)$. -/
theorem h0_tensorProduct_dual (hk : IsIntegrallyClosedIn k X.functionField)
    (L ω : InvertibleSheaf X)
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    (tensorProduct ω (dual L)).h0 k = L.h1 k := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  rw [h0_def, h1_def]
  exact (finrank_cohomology_one_eq_finrank_cohomology_zero_tensor_dual
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.isFunctionField (k := k)) hk L ω (curveCanonicalBundle_def hk ▸ hω)).symm

/-- **Serre duality for `h1` of the residual bundle**: for any representative `ω` of the canonical
line-bundle class, $h^1_k(X, \omega \otimes L^\vee) = h^0_k(X, L)$. -/
theorem h1_tensorProduct_dual (hk : IsIntegrallyClosedIn k X.functionField)
    (L ω : InvertibleSheaf X)
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    (tensorProduct ω (dual L)).h1 k = L.h0 k := by
  have hinv : LineBundleClass.mk (tensorProduct ω (dual (tensorProduct ω (dual L)))) =
      LineBundleClass.mk L := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk]
    simp [-LineBundleClass.inv_mk, mul_left_comm]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hinv
  rw [← h0_tensorProduct_dual hk (tensorProduct ω (dual L)) ω hω, h0_congr e]

/-- Every representative `ω` of the canonical line-bundle class has degree $2g - 2$. -/
theorem eulerDegree_of_mk_eq_canonicalBundle
    (hk : IsIntegrallyClosedIn k X.functionField) {ω : InvertibleSheaf X}
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    ω.eulerDegree k = 2 * (X.genus k : ℤ) - 2 := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hω
  rw [eulerDegree_congr k e, curveCanonicalBundle_def hk]
  exact eulerDegree_canonicalBundle
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.isFunctionField (k := k)) hk

/-- Every representative `ω` of the canonical line-bundle class has $h^0_k(X, \omega) = g$. -/
theorem h0_eq_genus_of_mk_eq_canonicalBundle (hk : IsIntegrallyClosedIn k X.functionField)
    {ω : InvertibleSheaf X}
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    ω.h0 k = X.genus k := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  rw [h0_def]
  exact finrank_cohomology_zero_eq_genus_of_mk_eq_canonicalBundle
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.isFunctionField (k := k)) hk ω (curveCanonicalBundle_def hk ▸ hω)

/-- Every representative `ω` of the canonical line-bundle class has $h^1_k(X, \omega) = 1$. -/
theorem h1_eq_one_of_mk_eq_canonicalBundle (hk : IsIntegrallyClosedIn k X.functionField)
    {ω : InvertibleSheaf X}
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    ω.h1 k = 1 := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  rw [h1_def]
  exact finrank_cohomology_one_eq_one_of_mk_eq_canonicalBundle
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.isFunctionField (k := k)) hk ω (curveCanonicalBundle_def hk ▸ hω)

/-- **Degree of the Serre-dual residual twist**: for any representative `ω` of the canonical
line-bundle class, $\deg_k(\omega \otimes L^\vee) = (2g - 2) - \deg_k(L)$. -/
theorem eulerDegree_tensorProduct_dual (hk : IsIntegrallyClosedIn k X.functionField)
    (L ω : InvertibleSheaf X)
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    (tensorProduct ω (dual L)).eulerDegree k = 2 * (X.genus k : ℤ) - 2 - L.eulerDegree k := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.inv_mk, LineBundleClass.eulerDegree_mul k hdim,
    LineBundleClass.eulerDegree_inv k hdim, LineBundleClass.eulerDegree_mk,
    LineBundleClass.eulerDegree_mk, eulerDegree_of_mk_eq_canonicalBundle hk hω]
  ring

/-- **Serre duality invariance of the Clifford index**: for any representative `ω` of the
canonical line-bundle class, $\mathrm{cliff}_k(\omega \otimes L^\vee) = \mathrm{cliff}_k(L)$. -/
theorem cliffordIndex_tensorProduct_dual (hk : IsIntegrallyClosedIn k X.functionField)
    (L ω : InvertibleSheaf X)
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    (tensorProduct ω (dual L)).cliffordIndex k = L.cliffordIndex k := by
  have hrr := h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
  rw [cliffordIndex_def, cliffordIndex_def, eulerDegree_tensorProduct_dual hk L ω hω,
    h0_tensorProduct_dual hk L ω hω]; linarith

/-- **Serre duality symmetry of `IsCliffordSpecial`**: $\omega \otimes L^\vee$ is
Clifford-special if and only if $L$ is Clifford-special. -/
theorem isCliffordSpecial_tensorProduct_dual_iff (hk : IsIntegrallyClosedIn k X.functionField)
    (L ω : InvertibleSheaf X)
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    (tensorProduct ω (dual L)).IsCliffordSpecial k ↔ L.IsCliffordSpecial k := by
  rw [isCliffordSpecial_iff, isCliffordSpecial_iff, h0_tensorProduct_dual hk L ω hω,
    h1_tensorProduct_dual hk L ω hω, and_comm]

/-- **Serre duality symmetry of `IsCliffordContributing`**: $\omega \otimes L^\vee$ is
Clifford-contributing if and only if $L$ is Clifford-contributing. -/
theorem isCliffordContributing_tensorProduct_dual_iff
    (hk : IsIntegrallyClosedIn k X.functionField) (L ω : InvertibleSheaf X)
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    (tensorProduct ω (dual L)).IsCliffordContributing k ↔ L.IsCliffordContributing k := by
  rw [isCliffordContributing_iff, isCliffordContributing_iff, h0_tensorProduct_dual hk L ω hω,
    h1_tensorProduct_dual hk L ω hω, and_comm]

/-- Every representative `ω` of the canonical line-bundle class has Clifford index `0`. -/
theorem cliffordIndex_of_mk_eq_canonicalBundle (hk : IsIntegrallyClosedIn k X.functionField)
    {ω : InvertibleSheaf X}
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    ω.cliffordIndex k = 0 := by
  rw [cliffordIndex_def, eulerDegree_of_mk_eq_canonicalBundle hk hω,
    h0_eq_genus_of_mk_eq_canonicalBundle hk hω]; ring

/-- The canonical line bundle `curveCanonicalBundle hk` has Clifford index `0`. -/
theorem cliffordIndex_curveCanonicalBundle (hk : IsIntegrallyClosedIn k X.functionField) :
    (curveCanonicalBundle hk).cliffordIndex k = 0 := cliffordIndex_of_mk_eq_canonicalBundle hk rfl

/-- **Special degree upper bound**: if `L` is special ($h^1_k(X, L) > 0$) on a regular proper
curve over `k` with `k` integrally closed in `k(X)`, then $\deg_k(L) \le 2g - 2$. -/
theorem IsSpecial.eulerDegree_le_two_mul_genus_sub_two
    (hk : IsIntegrallyClosedIn k X.functionField) {L : InvertibleSheaf X} (hL : L.IsSpecial k) :
    L.eulerDegree k ≤ 2 * (X.genus k : ℤ) - 2 := by
  have heff : (tensorProduct (curveCanonicalBundle hk) (dual L)).IsEffective k := by
    rw [isEffective_iff, h0_tensorProduct_dual hk L (curveCanonicalBundle hk) rfl]; exact hL
  have hnonneg := heff.eulerDegree_nonneg
  rw [eulerDegree_tensorProduct_dual hk L (curveCanonicalBundle hk) rfl] at hnonneg
  linarith

/-- **Canonical recognition at degree `2g - 2`**: if `L` is special ($h^1_k(X, L) > 0$), then
$\deg_k(L) = 2g - 2$ if and only if $[L] = [\omega]$ in `LineBundleClass X` for any canonical
representative `ω`. -/
theorem IsSpecial.eulerDegree_eq_two_mul_genus_sub_two_iff
    (hk : IsIntegrallyClosedIn k X.functionField) {L ω : InvertibleSheaf X} (hL : L.IsSpecial k)
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    L.eulerDegree k = 2 * (X.genus k : ℤ) - 2 ↔ LineBundleClass.mk L = LineBundleClass.mk ω := by
  have heff : (tensorProduct ω (dual L)).IsEffective k := by
    rw [isEffective_iff, h0_tensorProduct_dual hk L ω hω]; exact hL
  have hiff := heff.eulerDegree_eq_zero_iff
  rw [eulerDegree_tensorProduct_dual hk L ω hω, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.inv_mk] at hiff
  constructor
  · intro hdeg; exact (mul_inv_eq_one.mp (hiff.mp (by linarith))).symm
  · intro hclass; have := hiff.mpr (by rw [hclass, mul_inv_cancel]); linarith

/-- Every Clifford-special invertible sheaf `L` lies in the Clifford degree range
$0 \le \deg_k(L) \le 2g - 2$. -/
theorem IsCliffordSpecial.eulerDegree_bounds (hk : IsIntegrallyClosedIn k X.functionField)
    {L : InvertibleSheaf X} (hL : L.IsCliffordSpecial k) :
    0 ≤ L.eulerDegree k ∧ L.eulerDegree k ≤ 2 * (X.genus k : ℤ) - 2 :=
  ⟨hL.isEffective.eulerDegree_nonneg, hL.isSpecial.eulerDegree_le_two_mul_genus_sub_two hk⟩

/-- Every Clifford-special invertible sheaf satisfies Clifford's inequality
$2 h^0_k(X, L) \le \deg_k(L) + 2$. -/
theorem IsCliffordSpecial.two_mul_h0_le_eulerDegree_add_two
    (hk : IsIntegrallyClosedIn k X.functionField) {L : InvertibleSheaf X}
    (hL : L.IsCliffordSpecial k) : 2 * (L.h0 k : ℤ) ≤ L.eulerDegree k + 2 :=
  let ⟨h0_deg, h2g⟩ := hL.eulerDegree_bounds hk
  InvertibleSheaf.two_mul_h0_le_eulerDegree_add_two hk h0_deg h2g

/-- Every Clifford-special invertible sheaf has nonnegative Clifford index
$0 \le \mathrm{cliff}_k(L)$. -/
theorem IsCliffordSpecial.cliffordIndex_nonneg (hk : IsIntegrallyClosedIn k X.functionField)
    {L : InvertibleSheaf X} (hL : L.IsCliffordSpecial k) : 0 ≤ L.cliffordIndex k :=
  let ⟨h0_deg, h2g⟩ := hL.eulerDegree_bounds hk
  InvertibleSheaf.cliffordIndex_nonneg hk h0_deg h2g

/-- Every Clifford-contributing invertible sheaf has nonnegative Clifford index
$0 \le \mathrm{cliff}_k(L)$. -/
theorem IsCliffordContributing.cliffordIndex_nonneg (hk : IsIntegrallyClosedIn k X.functionField)
    {L : InvertibleSheaf X} (hL : L.IsCliffordContributing k) : 0 ≤ L.cliffordIndex k :=
  hL.isCliffordSpecial.cliffordIndex_nonneg hk

/-- **High-degree `H¹` vanishing** (`Subsingleton` form): if $\deg_k(L) > 2g - 2$, then
`H^1(X, L)` is subsingleton. -/
theorem subsingleton_cohomology_one_of_gt_two_mul_genus_sub_two
    (hk : IsIntegrallyClosedIn k X.functionField) {L : InvertibleSheaf X}
    (hdeg : 2 * (X.genus k : ℤ) - 2 < L.eulerDegree k) :
    Subsingleton (Scheme.Modules.Cohomology L.obj 1) := by
  rw [Scheme.genus_def] at hdeg
  exact subsingleton_cohomology_one_of_two_mul_genus_sub_two_lt_eulerDegree
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.isFunctionField (k := k)) hk L hdeg

/-- **High-degree nonspeciality**: if $\deg_k(L) > 2g - 2$, then `L` is nonspecial
($h^1_k(X, L) = 0$). -/
theorem isNonspecial_of_two_mul_genus_sub_two_lt_eulerDegree
    (hk : IsIntegrallyClosedIn k X.functionField) {L : InvertibleSheaf X}
    (hdeg : 2 * (X.genus k : ℤ) - 2 < L.eulerDegree k) : L.IsNonspecial k :=
  subsingleton_cohomology_one_iff_isNonspecial.mp
    (subsingleton_cohomology_one_of_gt_two_mul_genus_sub_two hk hdeg)

/-- **High-degree `h0` formula**: if $\deg_k(L) > 2g - 2$, then
$h^0_k(X, L) = \deg_k(L) + 1 - g$. -/
theorem h0_eq_eulerDegree_add_one_sub_genus (hk : IsIntegrallyClosedIn k X.functionField)
    {L : InvertibleSheaf X} (hdeg : 2 * (X.genus k : ℤ) - 2 < L.eulerDegree k) :
    (L.h0 k : ℤ) = L.eulerDegree k + 1 - X.genus k := by
  rw [h0_def, Scheme.genus_def]; rw [Scheme.genus_def] at hdeg
  exact finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.isFunctionField (k := k)) hk L hdeg

end InvertibleSheaf

end RegularProperCurve

/-! ### Projective-line, Klein-quartic, and hyperelliptic speciality witnesses -/

namespace projectiveLine

section Field
variable (k : Type u) [Field k]
/-- On $\mathbb{P}^1_k$, the trivial sheaf has $h^0_k(\mathbb{P}^1_k, \mathcal{O}) = 1$. -/
@[simp, grind =] theorem h0_trivial : (InvertibleSheaf.trivial (projectiveLine k)).h0 k = 1 :=
  (cohomologyZeroTrivialLinearEquiv k).finrank_eq.trans (Module.finrank_self k)

/-- On $\mathbb{P}^1_k$, the trivial sheaf has $h^1_k(\mathbb{P}^1_k, \mathcal{O}) = 0$. -/
@[grind =] theorem h1_trivial : (InvertibleSheaf.trivial (projectiveLine k)).h1 k = 0 := by
  rw [InvertibleSheaf.h1_trivial, genus_eq_zero]

/-- On $\mathbb{P}^1_k$, the trivial invertible sheaf is effective. -/
theorem isEffective_trivial : (InvertibleSheaf.trivial (projectiveLine k)).IsEffective k := by
  rw [InvertibleSheaf.isEffective_iff, h0_trivial]; exact Nat.zero_lt_one

/-- On $\mathbb{P}^1_k$, the trivial invertible sheaf is nonspecial. -/
theorem isNonspecial_trivial : (InvertibleSheaf.trivial (projectiveLine k)).IsNonspecial k := by
  rw [InvertibleSheaf.isNonspecial_iff, h1_trivial]

/-- On $\mathbb{P}^1_k$, the trivial invertible sheaf is not special. -/
theorem not_isSpecial_trivial : ¬ (InvertibleSheaf.trivial (projectiveLine k)).IsSpecial k :=
  InvertibleSheaf.isNonspecial_iff_not_isSpecial.mp (isNonspecial_trivial k)

/-- On $\mathbb{P}^1_k$, the trivial invertible sheaf has Clifford index `0`. -/
@[simp, grind =] theorem cliffordIndex_trivial :
    (InvertibleSheaf.trivial (projectiveLine k)).cliffordIndex k = 0 := by
  rw [InvertibleSheaf.cliffordIndex_def, InvertibleSheaf.eulerDegree_trivial, h0_trivial]; ring

/-- Over any field `k`, `k` is integrally closed in the function field of `projectiveLine k`. -/
theorem isIntegrallyClosedIn_functionField :
    IsIntegrallyClosedIn k (projectiveLine k).functionField :=
  (functionFieldEquiv k).isIntegrallyClosedIn.mpr (isIntegrallyClosedIn_ratFunc (k := k))

/-- No invertible sheaf on $\mathbb{P}^1_k$ is Clifford-special, since $g(\mathbb{P}^1_k) = 0$
makes the Clifford degree window $[0, 2g - 2] = [0, -2]$ empty. -/
theorem not_isCliffordSpecial (L : InvertibleSheaf (projectiveLine k)) :
    ¬ L.IsCliffordSpecial k := by
  intro hL
  have ⟨h0_deg, h2g⟩ := hL.eulerDegree_bounds (isIntegrallyClosedIn_functionField k)
  rw [genus_eq_zero] at h2g; omega

/-- No invertible sheaf on $\mathbb{P}^1_k$ is Clifford-contributing. -/
theorem not_isCliffordContributing (L : InvertibleSheaf (projectiveLine k)) :
    ¬ L.IsCliffordContributing k := fun hL ↦ not_isCliffordSpecial k L hL.isCliffordSpecial

end Field
/-- On $\mathbb{P}^1_{\mathbb{Q}}$, the canonical bundle `curveCanonicalBundle` has degree `-2`,
`h0 = 0`, and `h1 = 1`, hence is special, not effective, and not nonspecial. -/
theorem isSpecial_canonicalBundle_rat :
    Nontrivial (projectiveLine ℚ) ∧
      let ω := InvertibleSheaf.curveCanonicalBundle (isIntegrallyClosedIn_functionField ℚ)
      ω.eulerDegree ℚ = -2 ∧ ω.h0 ℚ = 0 ∧ ω.h1 ℚ = 1 ∧
        ω.IsSpecial ℚ ∧ ¬ ω.IsEffective ℚ ∧ ¬ ω.IsNonspecial ℚ := by
  have hk := isIntegrallyClosedIn_functionField ℚ
  let ω := InvertibleSheaf.curveCanonicalBundle hk
  have hdeg : ω.eulerDegree ℚ = -2 := by
    have h := InvertibleSheaf.eulerDegree_of_mk_eq_canonicalBundle hk (ω := ω) rfl
    rw [genus_eq_zero] at h; norm_num at h; exact h
  have hh0 : ω.h0 ℚ = 0 :=
    (InvertibleSheaf.h0_eq_genus_of_mk_eq_canonicalBundle hk (ω := ω) rfl).trans (genus_eq_zero ℚ)
  have hh1 : ω.h1 ℚ = 1 := InvertibleSheaf.h1_eq_one_of_mk_eq_canonicalBundle hk (ω := ω) rfl
  refine ⟨nontrivial_of_isCurveOver ℚ, hdeg, hh0, hh1, ?_, ?_, ?_⟩
  · rw [InvertibleSheaf.isSpecial_iff, hh1]; exact Nat.zero_lt_one
  · rw [InvertibleSheaf.isEffective_iff, hh0]; omega
  · rw [InvertibleSheaf.isNonspecial_iff, hh1]; omega

end projectiveLine

namespace projectivePlaneCurve
/-- On the Klein quartic over `ℚ` ($g = 3$), the canonical bundle has degree `4`, `h0 = 3`,
`h1 = 1`, and Clifford index `0`, so it is Clifford-special and not Clifford-contributing. -/
theorem isCliffordSpecial_canonical_kleinQuartic_rat :
    have := isCurveOver_kleinQuartic (by norm_num : (7 : ℚ) ≠ 0)
    have := isDiscreteValuationRing_stalk (isHomogeneous_kleinQuartic ℚ)
      (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure ℚ) (by norm_num))
    let ω := InvertibleSheaf.curveCanonicalBundle
      (isIntegrallyClosedIn_functionField_kleinQuartic (by norm_num : (7 : ℚ) ≠ 0))
    Nontrivial (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ)) ∧
      ω.eulerDegree ℚ = 4 ∧ ω.h0 ℚ = 3 ∧ ω.h1 ℚ = 1 ∧ ω.cliffordIndex ℚ = 0 ∧
      ω.IsCliffordSpecial ℚ ∧ ¬ ω.IsCliffordContributing ℚ := by
  have h7 : (7 : ℚ) ≠ 0 := by norm_num
  have := isCurveOver_kleinQuartic h7
  have := isDiscreteValuationRing_stalk (isHomogeneous_kleinQuartic ℚ)
    (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure ℚ) h7)
  have hk := isIntegrallyClosedIn_functionField_kleinQuartic h7
  let ω := InvertibleSheaf.curveCanonicalBundle hk
  have hg : (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ)).genus ℚ = 3 :=
    genus_kleinQuartic h7
  have hdeg : ω.eulerDegree ℚ = 4 := by
    have h := InvertibleSheaf.eulerDegree_of_mk_eq_canonicalBundle hk (ω := ω) rfl
    rw [hg] at h; norm_num at h; exact h
  have hh0 : ω.h0 ℚ = 3 :=
    (InvertibleSheaf.h0_eq_genus_of_mk_eq_canonicalBundle hk (ω := ω) rfl).trans hg
  have hh1 : ω.h1 ℚ = 1 := InvertibleSheaf.h1_eq_one_of_mk_eq_canonicalBundle hk (ω := ω) rfl
  have hcliff : ω.cliffordIndex ℚ = 0 :=
    InvertibleSheaf.cliffordIndex_of_mk_eq_canonicalBundle hk (ω := ω) rfl
  refine ⟨nontrivial_of_isCurveOver ℚ, hdeg, hh0, hh1, hcliff, ?_, ?_⟩
  · rw [InvertibleSheaf.isCliffordSpecial_iff, hh0, hh1]; omega
  · rw [InvertibleSheaf.isCliffordContributing_iff, hh1]; omega

/-- Existential witness on the Klein quartic over `ℚ`: there exists a Clifford-special invertible
sheaf on the Klein quartic that is not Clifford-contributing. -/
theorem not_isCliffordContributing_kleinQuartic_rat :
    ∃ L : InvertibleSheaf (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ)),
      L.IsCliffordSpecial ℚ ∧ ¬ L.IsCliffordContributing ℚ := by
  have := isCurveOver_kleinQuartic (by norm_num : (7 : ℚ) ≠ 0)
  have := isDiscreteValuationRing_stalk (isHomogeneous_kleinQuartic ℚ)
    (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure ℚ) (by norm_num))
  obtain ⟨_, _, _, _, _, hcs, hnc⟩ := isCliffordSpecial_canonical_kleinQuartic_rat
  exact ⟨_, hcs, hnc⟩

/-- On the Klein quartic over `ℚ` ($g = 3$), the structure sheaf `trivial` has `h0 = 1`, `h1 = 3`,
and Clifford index `0`, so it is Clifford-special and not Clifford-contributing. -/
theorem isCliffordSpecial_trivial_kleinQuartic_rat :
    (InvertibleSheaf.trivial (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ))).h0 ℚ = 1 ∧
      (InvertibleSheaf.trivial (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ))).h1 ℚ = 3 ∧
      (InvertibleSheaf.trivial
        (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ))).cliffordIndex ℚ = 0 ∧
      (InvertibleSheaf.trivial
        (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ))).IsCliffordSpecial ℚ ∧
      ¬ (InvertibleSheaf.trivial
        (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ))).IsCliffordContributing ℚ := by
  have h7 : (7 : ℚ) ≠ 0 := by norm_num
  have := isCurveOver_kleinQuartic h7
  have := isDiscreteValuationRing_stalk (isHomogeneous_kleinQuartic ℚ)
    (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure ℚ) h7)
  have hk := isIntegrallyClosedIn_functionField_kleinQuartic h7
  have hh0 : (InvertibleSheaf.trivial
      (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ))).h0 ℚ = 1 :=
    InvertibleSheaf.h0_trivial_of_isIntegrallyClosedIn hk
  have hh1 : (InvertibleSheaf.trivial
      (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ))).h1 ℚ = 3 := by
    rw [InvertibleSheaf.h1_trivial]; exact genus_kleinQuartic h7
  have hcliff : (InvertibleSheaf.trivial
      (projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ))).cliffordIndex ℚ = 0 :=
    InvertibleSheaf.cliffordIndex_trivial_of_isIntegrallyClosedIn hk
  refine ⟨hh0, hh1, hcliff, ?_, ?_⟩
  · rw [InvertibleSheaf.isCliffordSpecial_iff, hh0, hh1]; omega
  · rw [InvertibleSheaf.isCliffordContributing_iff, hh0, hh1]; omega

end projectivePlaneCurve

/-! ### Genus-`3` hyperelliptic curve witness for `IsCliffordContributing` -/

section HyperellipticSepticWitness
variable (k : Type u) [Field k]
/-- The quadratic polynomial $Y^2 - (X^7 - 1) \in k(X)[Y]$ defining $y^2 = x^7 - 1$. -/
noncomputable def septicCurvePoly : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) (X ^ 7 - C 1))

/-- Unfolding identity for `septicCurvePoly`. -/
theorem septicCurvePoly_def :
    septicCurvePoly k = X ^ 2 - C (algebraMap k[X] (RatFunc k) (X ^ 7 - C 1)) := rfl

private theorem odd_natDegree_septic : Odd (X ^ 7 - C 1 : k[X]).natDegree := by
  rw [natDegree_X_pow_sub_C]; decide

private theorem squarefree_septic (h7 : (7 : k) ≠ 0) : Squarefree (X ^ 7 - C 1 : k[X]) := by
  simpa only [map_one] using (X_pow_sub_one_separable_iff.mpr h7).squarefree

/-- Over any field `k`, $Y^2 - (X^7 - 1)$ is irreducible over $k(X)$ because $X^7 - 1$ has odd
order $-7$ at $\infty$. -/
theorem irreducible_septicCurvePoly : Irreducible (septicCurvePoly k) := by
  rw [septicCurvePoly_def]
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  have hord := congrArg (Place.infty k).ord hb
  simp only [Place.ord_pow, Place.ord_infty, RatFunc.intDegree_polynomial,
    natDegree_X_pow_sub_C] at hord
  norm_num at hord; omega

/-- Canonical `Fact` witness that `septicCurvePoly k` is irreducible, enabling the `Field`
instance on `HyperellipticSeptic k`. -/
instance fact_irreducible_septicCurvePoly : Fact (Irreducible (septicCurvePoly k)) :=
  ⟨irreducible_septicCurvePoly k⟩

/-- The hyperelliptic function field $F = k(x)[y] / (y^2 - (x^7 - 1))$ over a field `k`. -/
noncomputable abbrev HyperellipticSeptic : Type u := AdjoinRoot (septicCurvePoly k)

private theorem root_septicCurvePoly_sq :
    (AdjoinRoot.root (septicCurvePoly k)) ^ 2 =
      algebraMap (RatFunc k) (HyperellipticSeptic k)
        (algebraMap k[X] (RatFunc k) (X ^ 7 - C 1)) := by
  have hroot := root_X_pow_sub_C_pow 2 (algebraMap k[X] (RatFunc k) (X ^ 7 - C 1))
  rw [← septicCurvePoly_def] at hroot
  simpa only [AdjoinRoot.algebraMap_eq] using hroot

private theorem adjoin_root_septicCurvePoly :
    (RatFunc k)⟮AdjoinRoot.root (septicCurvePoly k)⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top (septicCurvePoly k)

private theorem finrank_hyperellipticSeptic :
    Module.finrank (RatFunc k) (HyperellipticSeptic k) = 2 :=
  finrank_ratFunc_eq_two_of_sq_eq_of_odd (odd_natDegree_septic k)
    (adjoin_root_septicCurvePoly k) (root_septicCurvePoly_sq k)

/-- Scoped witness instance showing `HyperellipticSeptic k` is finite-dimensional (of degree `2`)
over `RatFunc k`. -/
scoped instance instFiniteDimensionalHyperellipticSeptic :
    FiniteDimensional (RatFunc k) (HyperellipticSeptic k) :=
  Module.finite_of_finrank_pos (by rw [finrank_hyperellipticSeptic k]; exact Nat.zero_lt_two)

/-- `HyperellipticSeptic k` is a one-variable algebraic function field over `k`. -/
theorem isFunctionField_hyperellipticSeptic : IsFunctionField k (HyperellipticSeptic k) :=
  isFunctionField_iff_functionField.mpr inferInstance

/-- The rational coordinate $x \in k(x)[y] / (y^2 - (x^7 - 1))$. -/
noncomputable def hyperellipticSepticCoordX : HyperellipticSeptic k :=
  algebraMap (RatFunc k) (HyperellipticSeptic k) RatFunc.X

/-- `hyperellipticSepticCoordX k` is transcendental over `k`. -/
theorem transcendental_hyperellipticSepticCoordX :
    Transcendental k (hyperellipticSepticCoordX k) :=
  (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) (HyperellipticSeptic k))).mpr
      RatFunc.transcendental_X

/-- `hyperellipticSepticCoordX k` is nonzero. -/
theorem hyperellipticSepticCoordX_ne_zero : hyperellipticSepticCoordX k ≠ 0 :=
  (transcendental_hyperellipticSepticCoordX k).ne_zero

private theorem isIntegrallyClosedIn_hyperellipticSeptic :
    IsIntegrallyClosedIn k (HyperellipticSeptic k) :=
  isIntegrallyClosedIn_of_sq_eq_of_odd (odd_natDegree_septic k)
    (adjoin_root_septicCurvePoly k) (root_septicCurvePoly_sq k)

private theorem genus_hyperellipticSeptic (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    genus k (HyperellipticSeptic k) = 3 := by
  have h := genus_eq_of_sq_eq h2 (squarefree_septic k h7) (odd_natDegree_septic k).pos
    (adjoin_root_septicCurvePoly k) (root_septicCurvePoly_sq k)
  simpa only [natDegree_X_pow_sub_C] using h

private theorem finrank_adjoin_hyperellipticSepticCoordX (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    Module.finrank k⟮hyperellipticSepticCoordX k⟯ (HyperellipticSeptic k) = 2 := by
  have : Algebra.IsSeparable (RatFunc k) (HyperellipticSeptic k) :=
    (finiteDimensional_and_isSeparable_of_sq_eq h2 (squarefree_septic k h7)
      (odd_natDegree_septic k).pos (adjoin_root_septicCurvePoly k)
      (root_septicCurvePoly_sq k)).2
  let ux : (HyperellipticSeptic k)ˣ :=
    Units.mk0 (hyperellipticSepticCoordX k) (hyperellipticSepticCoordX_ne_zero k)
  have hpoles : Divisor.poles (isFunctionField_hyperellipticSeptic k) ux =
      Divisor.conorm k (HyperellipticSeptic k) (Divisor.poles (IsFunctionField.ratFunc k)
        (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero)) := by
    rw [Divisor.conorm_poles k (HyperellipticSeptic k) (IsFunctionField.ratFunc k)
      (isFunctionField_hyperellipticSeptic k)]
    congr 1; ext; rfl
  have h := Divisor.finrank_mul_degree_conorm_of_isSeparable
    (k' := k) (F' := HyperellipticSeptic k)
    (Divisor.poles (IsFunctionField.ratFunc k)
      (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero))
  rw [← hpoles, Divisor.degree_poles (isFunctionField_hyperellipticSeptic k) ux
      (transcendental_hyperellipticSepticCoordX k), Divisor.poles_X, Divisor.degree_ofPoint,
    Place.degree_infty, Module.finrank_self, finrank_hyperellipticSeptic k, Units.val_mk0] at h
  omega

/-- The regular proper curve $X_{\mathrm{hyp}}$ over `k` built as the two-chart model of
$F = k(x)[y] / (y^2 - (x^7 - 1))$. -/
noncomputable abbrev hyperellipticSepticCurve : Scheme.{u} :=
  twoChartModel (isFunctionField_hyperellipticSeptic k) (hyperellipticSepticCoordX_ne_zero k)

/-- The hyperelliptic $g^1_2$ pencil invertible sheaf $\mathcal{O}_{X_{\mathrm{hyp}}}((x)_\infty)$
on `hyperellipticSepticCurve k`. -/
noncomputable def hyperellipticSepticPencilSheaf :
    InvertibleSheaf (hyperellipticSepticCurve k) :=
  SchemeWeilDivisor.toInvertibleSheaf
    twoChartModel.coheight_le_one
    ((twoChartModel.equivDivisor (transcendental_hyperellipticSepticCoordX k)).symm
      (Divisor.poles (isFunctionField_hyperellipticSeptic k)
        (Units.mk0 (hyperellipticSepticCoordX k) (hyperellipticSepticCoordX_ne_zero k))))

/-- Away from characteristics `2` and `7`, `hyperellipticSepticCurve k` is a nontrivial genus-`3`
curve whose pencil sheaf `hyperellipticSepticPencilSheaf k` has degree `2`, `h0 = 2`, `h1 = 2`,
and Clifford index `0`, hence satisfies `IsCliffordContributing k`. -/
theorem isCliffordContributing_hyperellipticSepticPencilSheaf
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    Nontrivial (hyperellipticSepticCurve k) ∧
      (hyperellipticSepticPencilSheaf k).eulerDegree k = 2 ∧
      (hyperellipticSepticPencilSheaf k).h0 k = 2 ∧
      (hyperellipticSepticPencilSheaf k).h1 k = 2 ∧
      (hyperellipticSepticPencilSheaf k).cliffordIndex k = 0 ∧
      (hyperellipticSepticPencilSheaf k).IsCliffordContributing k := by
  have : (hyperellipticSepticCurve k).IsCurveOver k :=
    twoChartModel.isCurveOver (hF := isFunctionField_hyperellipticSeptic k)
      (hx := hyperellipticSepticCoordX_ne_zero k) (transcendental_hyperellipticSepticCoordX k)
  have hkX : IsIntegrallyClosedIn k (hyperellipticSepticCurve k).functionField :=
    twoChartModel.isIntegrallyClosedIn_functionField (transcendental_hyperellipticSepticCoordX k)
      (isIntegrallyClosedIn_hyperellipticSeptic k)
  have hgX : (hyperellipticSepticCurve k).genus k = 3 := by
    rw [twoChartModel.genus_eq_genus (transcendental_hyperellipticSepticCoordX k)
      (isIntegrallyClosedIn_hyperellipticSeptic k), genus_hyperellipticSeptic k h2 h7]
  let ux : (HyperellipticSeptic k)ˣ :=
    Units.mk0 (hyperellipticSepticCoordX k) (hyperellipticSepticCoordX_ne_zero k)
  set Pdiv : Divisor k (HyperellipticSeptic k) :=
    Divisor.poles (isFunctionField_hyperellipticSeptic k) ux
  set D : SchemeWeilDivisor (hyperellipticSepticCurve k) :=
    (twoChartModel.equivDivisor (transcendental_hyperellipticSepticCoordX k)).symm Pdiv
  have hPdeg : Divisor.degree Pdiv = 2 := by
    rw [Divisor.degree_poles (isFunctionField_hyperellipticSeptic k) ux
      (transcendental_hyperellipticSepticCoordX k), Units.val_mk0,
      finrank_adjoin_hyperellipticSepticCoordX k h2 h7]; norm_num
  have hobj : (hyperellipticSepticPencilSheaf k).obj ≅ SchemeWeilDivisor.sheaf D :=
    eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj twoChartModel.coheight_le_one D)
  have hdeg : (hyperellipticSepticPencilSheaf k).eulerDegree k = 2 := by
    rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k
      (Scheme.IsCurveOver.coheight_le_one (k := k)) hobj,
      twoChartModel.relativeDegree_equivDivisor_symm (transcendental_hyperellipticSepticCoordX k),
      hPdeg]
  have hh0_ge : 2 ≤ (hyperellipticSepticPencilSheaf k).h0 k := by
    rw [InvertibleSheaf.h0_def, Scheme.Modules.finrank_cohomology_congr k hobj 0,
      twoChartModel.finrank_cohomology_zero_sheaf_eq_dim
        (transcendental_hyperellipticSepticCoordX k),
      AddEquiv.apply_symm_apply]
    simpa only [one_smul] using le_dim_zsmul_poles (isFunctionField_hyperellipticSeptic k) ux
      (transcendental_hyperellipticSepticCoordX k) (n := 2) (m := 1) (by omega)
  have hh0_le : 2 * ((hyperellipticSepticPencilSheaf k).h0 k : ℤ) ≤ 4 := by
    have h := InvertibleSheaf.two_mul_h0_le_eulerDegree_add_two hkX
      (L := hyperellipticSepticPencilSheaf k) (by omega) (by rw [hdeg, hgX]; omega)
    omega
  have hh0 : (hyperellipticSepticPencilSheaf k).h0 k = 2 := by omega
  have hh1 : (hyperellipticSepticPencilSheaf k).h1 k = 2 := by
    have hrr := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hkX
      (hyperellipticSepticPencilSheaf k)
    rw [hh0, hdeg, hgX] at hrr; omega
  have hcliff : (hyperellipticSepticPencilSheaf k).cliffordIndex k = 0 := by
    rw [InvertibleSheaf.cliffordIndex_def, hdeg, hh0]; ring
  refine ⟨nontrivial_of_isCurveOver k, hdeg, hh0, hh1, hcliff, ?_⟩
  rw [InvertibleSheaf.isCliffordContributing_iff, hh0, hh1]; exact ⟨le_rfl, le_rfl⟩

/-- **Concrete rational hyperelliptic Clifford-contributing witness** ($y^2 = x^7 - 1$ over `ℚ`):
`hyperellipticSepticPencilSheaf ℚ` on the nontrivial genus-`3` curve `hyperellipticSepticCurve ℚ`
has degree `2`, `h0 = 2`, `h1 = 2`, and Clifford index `0`, so it satisfies
`IsCliffordContributing ℚ`. -/
theorem isCliffordContributing_hyperellipticSepticPencilSheaf_rat :
    Nontrivial (hyperellipticSepticCurve ℚ) ∧
      (hyperellipticSepticPencilSheaf ℚ).eulerDegree ℚ = 2 ∧
      (hyperellipticSepticPencilSheaf ℚ).h0 ℚ = 2 ∧
      (hyperellipticSepticPencilSheaf ℚ).h1 ℚ = 2 ∧
      (hyperellipticSepticPencilSheaf ℚ).cliffordIndex ℚ = 0 ∧
      (hyperellipticSepticPencilSheaf ℚ).IsCliffordContributing ℚ :=
  isCliffordContributing_hyperellipticSepticPencilSheaf ℚ (by norm_num) (by norm_num)

end HyperellipticSepticWitness

end TauCeti.AlgebraicGeometry
