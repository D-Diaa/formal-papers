module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deligne–Burgos Dolbeault Complexes and Bott–Chern Cohomology

This module develops the algebraic and homological theory of real Dolbeault differential
complexes, Bott–Chern quotients, Bott–Chern and de Rham cohomology, Burgos's truncated Deligne
complex, and associative Deligne–Burgos products following J. I. Burgos Gil, J. Kramer, and
U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math. Jussieu 6 (2007), 1–172,
§§1.1–1.4 and §5.1, together with J. I. Burgos, *Arithmetic Chow rings and Deligne–Beilinson
cohomology*, J. Algebraic Geom. 6 (1997), 335–377.

## Main declarations

- `DeligneDolbeaultComplex`: real vector space equipped with square-zero anticommuting
  differentials $\partial$ (`dHol`) and $\bar\partial$ (`dBar`), total exterior derivative
  `totalD` ($d = \partial + \bar\partial$), twisted differential `dTwisted`
  ($d^c = \partial - \bar\partial$), and Bott–Chern operator `ddbar`
  ($d d^c = -2 \partial \circ \bar\partial = \bar\partial \circ \partial -
  \partial \circ \bar\partial$).
- `dolbeaultCoboundary`, `BottChernQuotient`, `ClosedFormSubspace`, `BiclosedFormSubspace`,
  `ddbarQuot`, `BottChernCohomology`: subspace filtrations, Bott–Chern quotient space
  $\widetilde{E} = E / (\mathrm{im}\,\partial + \mathrm{im}\,\bar\partial)$, descended $d d^c$
  operator, and Bott–Chern cohomology.
- `burgosDeligneDiff`, `BurgosGreenPair`, `exact_subtype_burgosDeligneDiff`,
  `exact_burgosDeligneDiff_bottChernClass`, `burgosEvenCohomologyEquiv`: Burgos's truncated
  Deligne differential $d_{\mathscr{D}} = -d d^c$, arithmetic Green pairs, and exactness of the
  four-term Bott–Chern comparison sequence.
- `DeligneDolbeaultAlgebra`, `GradedDolbeaultComplex`, `endDolbeaultAlgebra`,
  `mulBiclosedRight`, `bottChernMk_mul_ddbar_eq_ddbar_mul`:
  $\mathbb{Z}/2\mathbb{Z}$-graded differential Dolbeault algebras, internal graded endomorphism
  Dolbeault algebras, well-definedness of Bott–Chern multiplication by biclosed forms, and
  symmetry $[g_1 \cdot d d^c g_2] = [d d^c g_1 \cdot g_2]$ in `BottChernQuotient`.
- `complexLineBidegreeModel`, `complexLineEndAlgebra`, `polynomialDolbeaultComplex`,
  `polynomialEndAlgebra`, `nonAnticommutingDHol`, `koszulEndAlgebra`: concrete unconditional
  models in complex dimension $1$ and arbitrary dimension $n \ge 1$, together with sharpness
  counterexamples for anticommutativity and biclosedness.

## Source correspondence

- `\label{sec:burgos-dolbeault-complex}`: overview of Deligne–Burgos Dolbeault complexes.
- `\label{def:deligne-dolbeault-complex}`: `DeligneDolbeaultComplex`, `totalD`, `dTwisted`,
  `ddbar`, `opposite`, `prod`.
- `\label{thm:dolbeault-differential-identities}`: `ddbar_eq_dBar_comp_dHol_sub_dHol_comp_dBar`,
  `totalD_comp_dTwisted_eq_ddbar`, `totalD_comp_totalD`, `dTwisted_comp_dTwisted`,
  `ddbar_comp_ddbar`, `ddbar_comp_dHol`, `ddbar_comp_dBar`, `totalD_comp_ddbar`,
  `recover_dHol`, `recover_dBar`.
- `\label{thm:dolbeault-subspace-filtration}`: `dolbeaultCoboundary`, `ClosedFormSubspace`,
  `BiclosedFormSubspace`, `range_ddbar_le_range_dHol_inf_range_dBar`,
  `range_dHol_inf_range_dBar_le_dolbeaultCoboundary`, `dolbeaultCoboundary_le_ker_ddbar`,
  `biclosedFormSubspace_eq_ker_totalD_inf_ker_dTwisted`.
- `\label{def:bott-chern-quotient-cohomology}`: `BottChernQuotient`, `bottChernMk`,
  `ddbarToClosed`, `ddbarQuot`, `ddbarExactSubspace`, `BottChernCohomology`, `bottChernClass`.
- `\label{thm:bott-chern-derham}`: `ddbarQuot_bottChernMk`, `mem_ker_ddbarQuot_iff`,
  `mem_ddbarExactSubspace_iff`, `range_ddbarQuot_eq`.
- `\label{def:burgos-truncated-deligne}`: `burgosDeligneDiff`, `BurgosGreenPair`,
  `principalBurgosPair`, `curvatureDefect`.
- `\label{thm:burgos-four-term-exact}`: `ker_burgosDeligneDiff_subtype_injective`,
  `exact_subtype_burgosDeligneDiff`, `exact_burgosDeligneDiff_bottChernClass`,
  `exact_ddbarQuot_bottChernClass`, `bottChernClass_surjective`, `burgosEvenCohomologyEquiv`,
  `exact_principalBurgosPair_curvatureDefect`.
- `\label{def:deligne-dolbeault-algebra}`: `DeligneDolbeaultAlgebra`, `biclosedSubalgebra`,
  `prodDolbeaultAlgebra`, `GradedDolbeaultComplex`, `endDolbeaultAlgebra`.
- `\label{thm:bott-chern-biclosed-product}`: `dHol_one`, `dBar_one`, `totalD_mul`,
  `mul_mem_dolbeaultCoboundary_of_biclosed_right`, `mulBiclosedRight`, `mulBiclosedRight_mul`,
  `ddbar_mul_of_biclosed_right`, `burgosDeligneDiff_mulBiclosedRight`.
- `\label{thm:burgos-ddbar-symmetry}`: `mul_ddbar_sub_ddbar_mul_eq`,
  `mul_ddbar_sub_ddbar_mul_mem_dolbeaultCoboundary`, `bottChernMk_mul_ddbar_eq_ddbar_mul`.
- `\label{ex:complex-line-models}`: `complexLineBidegreeModel`, `complexLineGradedComplex`,
  `complexLineEndAlgebra`, `complexLineBidegree_ddbar_ne_zero`,
  `complexLineBidegree_strict_coboundary`, `complexLineEndAlgebra_ddbar_ne_zero`.
- `\label{thm:multivariable-polynomial-models}`: `PolynomialDolbeaultSpace`,
  `polynomialDolbeaultComplex`, `polynomialGradedComplex`, `polynomialEndAlgebra`,
  `polynomialDolbeault_ddbar_surjective_bideg`, `polynomialDolbeault_ddbar_ne_zero`,
  `polynomialEndAlgebra_nontrivial_symmetry`.
- `\label{thm:anticommutativity-sharpness}`: `nonAnticommutingDHol`, `nonAnticommutingDBar`,
  `nonAnticommuting_sharpness`, `koszulGradedComplex`, `koszulEndAlgebra`,
  `koszul_biclosed_sharpness`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.BurgosGreen.BurgosDolbeaultComplex

/-! ### 1. Real Dolbeault Differential Complexes and Twisted Differential Calculus -/

/-- A real Dolbeault differential complex on an `ℝ`-vector space `E`, consisting of square-zero
`ℝ`-linear operators `dHol` ($\partial$) and `dBar` ($\bar\partial$) that anticommute:
$\partial \circ \bar\partial + \bar\partial \circ \partial = 0$. -/
structure DeligneDolbeaultComplex (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- The holomorphic differential operator $\partial : E \to E$. -/
  dHol : E →ₗ[ℝ] E
  /-- The antiholomorphic differential operator $\bar\partial : E \to E$. -/
  dBar : E →ₗ[ℝ] E
  /-- Square-zero identity $\partial \circ \partial = 0$. -/
  dHol_comp_dHol : dHol.comp dHol = 0
  /-- Square-zero identity $\bar\partial \circ \bar\partial = 0$. -/
  dBar_comp_dBar : dBar.comp dBar = 0
  /-- Graded anticommutativity $\partial \circ \bar\partial + \bar\partial \circ \partial = 0$. -/
  dHol_comp_dBar_add_dBar_comp_dHol : dHol.comp dBar + dBar.comp dHol = 0

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (C : DeligneDolbeaultComplex E)

private lemma neg_two_smul_eq (y : E) : (-2 : ℝ) • y = -y - y := by
  have h2 : (-2 : ℝ) = -1 - 1 := by norm_num
  rw [h2, sub_smul, neg_one_smul, one_smul]

private lemma inv_two_smul_two_smul (y : E) : (2⁻¹ : ℝ) • ((2 : ℝ) • y) = y := by
  have h2 : (2⁻¹ : ℝ) * 2 = 1 := by norm_num
  rw [smul_smul, h2, one_smul]

/-- The total exterior differential $d = \partial + \bar\partial$. -/
def totalD : E →ₗ[ℝ] E := C.dHol + C.dBar

/-- The real twisted exterior differential $d^c = \partial - \bar\partial$, normalized so that
$d \circ d^c = \bar\partial \circ \partial - \partial \circ \bar\partial =
-2 \partial \bar\partial$. -/
def dTwisted : E →ₗ[ℝ] E := C.dHol - C.dBar

/-- The Bott–Chern differential operator $d d^c = -2 (\partial \circ \bar\partial)$. -/
def ddbar : E →ₗ[ℝ] E := (-2 : ℝ) • (C.dHol.comp C.dBar)

@[scoped simp] lemma dHol_dHol_apply (x : E) : C.dHol (C.dHol x) = 0 :=
  LinearMap.congr_fun C.dHol_comp_dHol x

@[scoped simp] lemma dBar_dBar_apply (x : E) : C.dBar (C.dBar x) = 0 :=
  LinearMap.congr_fun C.dBar_comp_dBar x

@[scoped simp] lemma totalD_apply (x : E) : totalD C x = C.dHol x + C.dBar x := rfl

@[scoped simp] lemma dTwisted_apply (x : E) : dTwisted C x = C.dHol x - C.dBar x := rfl

@[scoped simp] lemma ddbar_apply (x : E) : ddbar C x = (-2 : ℝ) • C.dHol (C.dBar x) := rfl

/-- Pointwise anticommutativity $\bar\partial(\partial x) = -\partial(\bar\partial x)$. -/
lemma dBar_dHol_apply (x : E) : C.dBar (C.dHol x) = -C.dHol (C.dBar x) := by
  have h := LinearMap.congr_fun C.dHol_comp_dBar_add_dBar_comp_dHol x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Operator-level anticommutativity $\bar\partial \circ \partial =
-\partial \circ \bar\partial$. -/
theorem dBar_comp_dHol_eq_neg : C.dBar.comp C.dHol = -(C.dHol.comp C.dBar) :=
  LinearMap.ext (dBar_dHol_apply C)

/-- Equivalence of the two standard real normalizations:
$d d^c = -2 (\partial \circ \bar\partial) =
\bar\partial \circ \partial - \partial \circ \bar\partial$. -/
theorem ddbar_eq_dBar_comp_dHol_sub_dHol_comp_dBar :
    ddbar C = C.dBar.comp C.dHol - C.dHol.comp C.dBar := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [ddbar_apply, LinearMap.sub_apply, LinearMap.comp_apply, dBar_dHol_apply,
    neg_two_smul_eq]

/-- Factorization $d \circ d^c = d d^c$ into total and twisted differentials. -/
theorem totalD_comp_dTwisted_eq_ddbar : (totalD C).comp (dTwisted C) = ddbar C := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, totalD_apply, dTwisted_apply, map_sub, dHol_dHol_apply,
    dBar_dBar_apply, dBar_dHol_apply, ddbar_apply, neg_two_smul_eq]
  abel

/-- Anticommutativity $d \circ d^c + d^c \circ d = 0$ of total and twisted differentials. -/
theorem totalD_comp_dTwisted_add_dTwisted_comp_totalD :
    (totalD C).comp (dTwisted C) + (dTwisted C).comp (totalD C) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, totalD_apply, dTwisted_apply, map_sub,
    map_add, dHol_dHol_apply, dBar_dBar_apply, dBar_dHol_apply, LinearMap.zero_apply]
  abel

/-- Square-zero identity $d \circ d = 0$ for the total exterior differential. -/
theorem totalD_comp_totalD : (totalD C).comp (totalD C) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, totalD_apply, map_add, dHol_dHol_apply, dBar_dBar_apply,
    dBar_dHol_apply, LinearMap.zero_apply]
  abel

/-- Square-zero identity $d^c \circ d^c = 0$ for the twisted real differential. -/
theorem dTwisted_comp_dTwisted : (dTwisted C).comp (dTwisted C) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, dTwisted_apply, map_sub, dHol_dHol_apply, dBar_dBar_apply,
    dBar_dHol_apply, LinearMap.zero_apply]
  abel

/-- Vanishing $(d d^c) \circ \partial = 0$ on the image of $\partial$. -/
theorem ddbar_comp_dHol : (ddbar C).comp C.dHol = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, ddbar_apply, dBar_dHol_apply, map_neg, dHol_dHol_apply,
    neg_zero, smul_zero, LinearMap.zero_apply]

/-- Vanishing $(d d^c) \circ \bar\partial = 0$ on the image of $\bar\partial$. -/
theorem ddbar_comp_dBar : (ddbar C).comp C.dBar = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, ddbar_apply, dBar_dBar_apply, map_zero, smul_zero,
    LinearMap.zero_apply]

/-- Vanishing $(d d^c) \circ d = 0$ on total coboundaries. -/
theorem ddbar_comp_totalD : (ddbar C).comp (totalD C) = 0 := by
  rw [totalD, LinearMap.comp_add, ddbar_comp_dHol, ddbar_comp_dBar, add_zero]

/-- Vanishing $(d d^c) \circ d^c = 0$ on twisted coboundaries. -/
theorem ddbar_comp_dTwisted : (ddbar C).comp (dTwisted C) = 0 := by
  rw [dTwisted, LinearMap.comp_sub, ddbar_comp_dHol, ddbar_comp_dBar, sub_zero]

/-- Holomorphic closedness $\partial \circ (d d^c) = 0$ of Bott–Chern coboundaries. -/
theorem dHol_comp_ddbar : C.dHol.comp (ddbar C) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, ddbar_apply, map_smul, dHol_dHol_apply, smul_zero,
    LinearMap.zero_apply]

/-- Antiholomorphic closedness $\bar\partial \circ (d d^c) = 0$ of Bott–Chern coboundaries. -/
theorem dBar_comp_ddbar : C.dBar.comp (ddbar C) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, ddbar_apply, map_smul, dBar_dHol_apply, dBar_dBar_apply,
    map_zero, neg_zero, smul_zero, LinearMap.zero_apply]

/-- Total closedness $d \circ (d d^c) = 0$ of Bott–Chern coboundaries. -/
theorem totalD_comp_ddbar : (totalD C).comp (ddbar C) = 0 := by
  rw [totalD, LinearMap.add_comp, dHol_comp_ddbar, dBar_comp_ddbar, add_zero]

/-- Twisted closedness $d^c \circ (d d^c) = 0$ of Bott–Chern coboundaries. -/
theorem dTwisted_comp_ddbar : (dTwisted C).comp (ddbar C) = 0 := by
  rw [dTwisted, LinearMap.sub_comp, dHol_comp_ddbar, dBar_comp_ddbar, sub_zero]

/-- Nilpotence $(d d^c) \circ (d d^c) = 0$ of the Bott–Chern operator. -/
theorem ddbar_comp_ddbar : (ddbar C).comp (ddbar C) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, ddbar_apply, map_smul]
  have h0 : C.dBar (C.dHol (C.dBar x)) = 0 := by
    rw [dBar_dHol_apply, dBar_dBar_apply, map_zero, neg_zero]
  rw [h0, map_zero, smul_zero, smul_zero, LinearMap.zero_apply]

/-- Recovery of $\partial = \frac{1}{2}(d + d^c)$ from the real differential pair $(d, d^c)$. -/
theorem recover_dHol : (2⁻¹ : ℝ) • (totalD C + dTwisted C) = C.dHol := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.add_apply, totalD_apply, dTwisted_apply]
  have hsum : C.dHol x + C.dBar x + (C.dHol x - C.dBar x) = (2 : ℝ) • C.dHol x := by
    rw [two_smul]
    abel
  rw [hsum, inv_two_smul_two_smul]

/-- Recovery of $\bar\partial = \frac{1}{2}(d - d^c)$ from the real differential pair $(d, d^c)$. -/
theorem recover_dBar : (2⁻¹ : ℝ) • (totalD C - dTwisted C) = C.dBar := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, totalD_apply, dTwisted_apply]
  have hsub : C.dHol x + C.dBar x - (C.dHol x - C.dBar x) = (2 : ℝ) • C.dBar x := by
    rw [two_smul]
    abel
  rw [hsub, inv_two_smul_two_smul]

/-- Conjugate (opposite) Dolbeault complex swapping $\partial$ and $\bar\partial$. -/
def opposite : DeligneDolbeaultComplex E where
  dHol := C.dBar
  dBar := C.dHol
  dHol_comp_dHol := C.dBar_comp_dBar
  dBar_comp_dBar := C.dHol_comp_dHol
  dHol_comp_dBar_add_dBar_comp_dHol := by
    rw [add_comm]
    exact C.dHol_comp_dBar_add_dBar_comp_dHol

/-- Binary direct product of two real Dolbeault differential complexes. -/
def prod {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (C₁ : DeligneDolbeaultComplex E₁) (C₂ : DeligneDolbeaultComplex E₂) :
    DeligneDolbeaultComplex (E₁ × E₂) where
  dHol := C₁.dHol.prodMap C₂.dHol
  dBar := C₁.dBar.prodMap C₂.dBar
  dHol_comp_dHol :=
    LinearMap.ext fun x ↦ Prod.ext (dHol_dHol_apply C₁ x.1) (dHol_dHol_apply C₂ x.2)
  dBar_comp_dBar :=
    LinearMap.ext fun x ↦ Prod.ext (dBar_dBar_apply C₁ x.1) (dBar_dBar_apply C₂ x.2)
  dHol_comp_dBar_add_dBar_comp_dHol :=
    LinearMap.ext fun x ↦ Prod.ext
      (LinearMap.congr_fun C₁.dHol_comp_dBar_add_dBar_comp_dHol x.1)
      (LinearMap.congr_fun C₂.dHol_comp_dBar_add_dBar_comp_dHol x.2)

/-! ### 2. Subspace Filtration, Bott–Chern Quotients, and Cohomology -/

/-- The Dolbeault coboundary subspace $\mathrm{im}\,\partial + \mathrm{im}\,\bar\partial
\subseteq E$. -/
def dolbeaultCoboundary : Submodule ℝ E := LinearMap.range C.dHol + LinearMap.range C.dBar

/-- The subspace $\ker d \subseteq E$ of $d$-closed forms. -/
def ClosedFormSubspace : Submodule ℝ E := LinearMap.ker (totalD C)

/-- The subspace $\ker \partial \cap \ker \bar\partial \subseteq E$ of biclosed forms. -/
def BiclosedFormSubspace : Submodule ℝ E := LinearMap.ker C.dHol ⊓ LinearMap.ker C.dBar

/-- Every $d d^c$-exact form lies simultaneously in $\mathrm{im}\,\partial$ and
$\mathrm{im}\,\bar\partial$:
$\mathrm{im}(d d^c) \le \mathrm{im}\,\partial \cap \mathrm{im}\,\bar\partial$. -/
theorem range_ddbar_le_range_dHol_inf_range_dBar :
    LinearMap.range (ddbar C) ≤ LinearMap.range C.dHol ⊓ LinearMap.range C.dBar := by
  rintro y ⟨x, rfl⟩
  refine ⟨⟨(-2 : ℝ) • C.dBar x, ?_⟩, ⟨(2 : ℝ) • C.dHol x, ?_⟩⟩
  · simp only [map_smul, ddbar_apply]
  · simp only [map_smul, dBar_dHol_apply, smul_neg, neg_smul, ddbar_apply]

/-- Inclusion $\mathrm{im}\,\partial \cap \mathrm{im}\,\bar\partial \le \mathrm{im}\,\partial +
\mathrm{im}\,\bar\partial$ into the Dolbeault coboundary subspace. -/
theorem range_dHol_inf_range_dBar_le_dolbeaultCoboundary :
    LinearMap.range C.dHol ⊓ LinearMap.range C.dBar ≤ dolbeaultCoboundary C :=
  inf_le_left.trans le_sup_left

/-- The Bott–Chern operator vanishes on $\mathrm{im}\,\partial + \mathrm{im}\,\bar\partial$:
$\mathrm{dolbeaultCoboundary}\,C \le \ker(d d^c)$. -/
theorem dolbeaultCoboundary_le_ker_ddbar :
    dolbeaultCoboundary C ≤ LinearMap.ker (ddbar C) := by
  rw [dolbeaultCoboundary, Submodule.add_eq_sup, sup_le_iff]
  exact ⟨fun _ ⟨u, hu⟩ ↦ hu ▸ LinearMap.congr_fun (ddbar_comp_dHol C) u,
    fun _ ⟨v, hv⟩ ↦ hv ▸ LinearMap.congr_fun (ddbar_comp_dBar C) v⟩

/-- Composite inclusion $\mathrm{im}(d d^c) \le \ker(d d^c)$. -/
theorem range_ddbar_le_ker_ddbar : LinearMap.range (ddbar C) ≤ LinearMap.ker (ddbar C) :=
  (range_ddbar_le_range_dHol_inf_range_dBar C).trans
    ((range_dHol_inf_range_dBar_le_dolbeaultCoboundary C).trans
      (dolbeaultCoboundary_le_ker_ddbar C))

/-- Every $d d^c$-exact element is biclosed:
$\mathrm{im}(d d^c) \le \ker \partial \cap \ker \bar\partial$. -/
theorem range_ddbar_le_biclosedFormSubspace :
    LinearMap.range (ddbar C) ≤ BiclosedFormSubspace C := by
  rintro y ⟨x, rfl⟩
  exact ⟨LinearMap.congr_fun (dHol_comp_ddbar C) x, LinearMap.congr_fun (dBar_comp_ddbar C) x⟩

/-- Over $\mathbb{R}$, a form is biclosed ($\partial \omega = 0$ and $\bar\partial \omega = 0$)
if and only if it is both $d$-closed and $d^c$-closed:
$\ker \partial \cap \ker \bar\partial = \ker d \cap \ker d^c$. -/
theorem biclosedFormSubspace_eq_ker_totalD_inf_ker_dTwisted :
    BiclosedFormSubspace C = LinearMap.ker (totalD C) ⊓ LinearMap.ker (dTwisted C) := by
  ext x
  simp only [BiclosedFormSubspace, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [totalD_apply, dTwisted_apply, h1, h2, add_zero, sub_zero, and_self]
  · rintro ⟨h1, h2⟩
    have hHol := LinearMap.congr_fun (recover_dHol C) x
    have hBar := LinearMap.congr_fun (recover_dBar C) x
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, h1, h2, add_zero,
      sub_zero, smul_zero] at hHol hBar
    exact ⟨hHol.symm, hBar.symm⟩

/-- Every biclosed form is $d$-closed: $\ker \partial \cap \ker \bar\partial \le \ker d$. -/
theorem biclosedFormSubspace_le_closedFormSubspace :
    BiclosedFormSubspace C ≤ ClosedFormSubspace C := by
  rw [biclosedFormSubspace_eq_ker_totalD_inf_ker_dTwisted]
  exact inf_le_left

/-- Every $d d^c$-exact form is $d$-closed: $\mathrm{im}(d d^c) \le \ker d$. -/
theorem range_ddbar_le_closedFormSubspace :
    LinearMap.range (ddbar C) ≤ ClosedFormSubspace C :=
  (range_ddbar_le_biclosedFormSubspace C).trans (biclosedFormSubspace_le_closedFormSubspace C)

/-- The Bott–Chern quotient space $\widetilde{E} = E / (\mathrm{im}\,\partial +
\mathrm{im}\,\bar\partial)$. -/
abbrev BottChernQuotient : Type _ := E ⧸ dolbeaultCoboundary C

/-- Canonical `ℝ`-linear quotient projection $E \to \widetilde{E}$. -/
def bottChernMk : E →ₗ[ℝ] BottChernQuotient C := (dolbeaultCoboundary C).mkQ

/-- Corestriction of $d d^c$ onto the subspace $\ker d$ of $d$-closed forms. -/
def ddbarToClosed : E →ₗ[ℝ] ClosedFormSubspace C :=
  (ddbar C).codRestrict (ClosedFormSubspace C) fun x ↦
    range_ddbar_le_closedFormSubspace C ⟨x, rfl⟩

@[scoped simp]
lemma coe_ddbarToClosed_apply (x : E) : (ddbarToClosed C x : E) = ddbar C x := rfl

/-- Kernel of `ddbarToClosed` agrees with $\ker(d d^c)$. -/
lemma ker_ddbarToClosed_eq : LinearMap.ker (ddbarToClosed C) = LinearMap.ker (ddbar C) := by
  ext x
  simp only [LinearMap.mem_ker, Subtype.ext_iff, coe_ddbarToClosed_apply, ZeroMemClass.coe_zero]

/-- Well-defined `ℝ`-linear Bott–Chern differential $\widetilde{E} \to \ker d$ descended from
$d d^c$ modulo $\mathrm{im}\,\partial + \mathrm{im}\,\bar\partial$. -/
def ddbarQuot : BottChernQuotient C →ₗ[ℝ] ClosedFormSubspace C :=
  (dolbeaultCoboundary C).liftQ (ddbarToClosed C) <| by
    rw [ker_ddbarToClosed_eq]
    exact dolbeaultCoboundary_le_ker_ddbar C

@[scoped simp]
lemma ddbarQuot_bottChernMk (x : E) : ddbarQuot C (bottChernMk C x) = ddbarToClosed C x := rfl

/-- Underlying form of `ddbarQuot` on a representative class `[x]` equals `ddbar C x`. -/
@[scoped simp]
lemma coe_ddbarQuot_bottChernMk (x : E) : (ddbarQuot C (bottChernMk C x) : E) = ddbar C x := rfl

/-- Surjectivity of the quotient projection $E \to \widetilde{E}$. -/
theorem bottChernMk_surjective : Function.Surjective (bottChernMk C) :=
  Submodule.mkQ_surjective (dolbeaultCoboundary C)

/-- A Bott–Chern class `[x]` lies in $\ker(\mathrm{ddbarQuot})$ if and only if $d d^c x = 0$. -/
theorem mem_ker_ddbarQuot_iff (x : E) :
    bottChernMk C x ∈ LinearMap.ker (ddbarQuot C) ↔ ddbar C x = 0 := by
  simp only [LinearMap.mem_ker, ddbarQuot_bottChernMk, Subtype.ext_iff, coe_ddbarToClosed_apply,
    ZeroMemClass.coe_zero]

/-- The subspace of $d d^c$-exact forms inside $\ker d$. -/
def ddbarExactSubspace : Submodule ℝ (ClosedFormSubspace C) := LinearMap.range (ddbarToClosed C)

/-- A closed form $\omega \in \ker d$ belongs to `ddbarExactSubspace` if and only if its ambient
vector in $E$ lies in $\mathrm{im}(d d^c)$. -/
theorem mem_ddbarExactSubspace_iff (ω : ClosedFormSubspace C) :
    ω ∈ ddbarExactSubspace C ↔ (ω : E) ∈ LinearMap.range (ddbar C) :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, congr_arg Subtype.val hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Range of `ddbarQuot` equals `ddbarExactSubspace`. -/
theorem range_ddbarQuot_eq : LinearMap.range (ddbarQuot C) = ddbarExactSubspace C := by
  ext ω
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨bottChernMk C x, hx⟩⟩
  obtain ⟨x, rfl⟩ := bottChernMk_surjective C q
  exact ⟨x, hq⟩

/-- Bott–Chern cohomology $H_{\mathrm{BC}}(C) = (\ker d) \mathbin{/\!/} \mathrm{im}(d d^c)$. -/
abbrev BottChernCohomology : Type _ := ClosedFormSubspace C ⧸ ddbarExactSubspace C

/-- Canonical `ℝ`-linear projection $\ker d \to H_{\mathrm{BC}}(C)$ sending a closed form to its
Bott–Chern cohomology class. -/
def bottChernClass : ClosedFormSubspace C →ₗ[ℝ] BottChernCohomology C :=
  (ddbarExactSubspace C).mkQ

/-! ### 3. Burgos's Truncated Deligne Complex and Exact Comparison Sequence -/

/-- Burgos's truncated Deligne differential $d_{\mathscr{D}} = -d d^c : \widetilde{E} \to \ker d$
linking potential classes in degree $2p-1$ to closed $(p,p)$-forms in degree $2p$. -/
def burgosDeligneDiff : BottChernQuotient C →ₗ[ℝ] ClosedFormSubspace C := -ddbarQuot C

@[scoped simp]
lemma burgosDeligneDiff_bottChernMk (x : E) :
    burgosDeligneDiff C (bottChernMk C x) = -ddbarToClosed C x := rfl

/-- Sign invariance of kernels: $\ker(d_{\mathscr{D}}) = \ker(\mathrm{ddbarQuot})$. -/
theorem ker_burgosDeligneDiff_eq_ker_ddbarQuot :
    LinearMap.ker (burgosDeligneDiff C) = LinearMap.ker (ddbarQuot C) :=
  LinearMap.ker_neg (ddbarQuot C)

/-- Sign invariance of images: $\mathrm{im}(d_{\mathscr{D}}) = \mathrm{ddbarExactSubspace}$. -/
theorem range_burgosDeligneDiff_eq_ddbarExactSubspace :
    LinearMap.range (burgosDeligneDiff C) = ddbarExactSubspace C := by
  rw [burgosDeligneDiff, LinearMap.range_neg, range_ddbarQuot_eq]

/-- Injectivity of the kernel inclusion $\ker(d_{\mathscr{D}}) \hookrightarrow \widetilde{E}$ at the
left end of Burgos's four-term sequence. -/
theorem ker_burgosDeligneDiff_subtype_injective :
    Function.Injective (LinearMap.ker (burgosDeligneDiff C)).subtype :=
  Submodule.subtype_injective (LinearMap.ker (burgosDeligneDiff C))

/-- Exactness at $\widetilde{E}$ in Burgos's comparison sequence:
$\ker(d_{\mathscr{D}}) \hookrightarrow \widetilde{E} \xrightarrow{d_{\mathscr{D}}} \ker d$. -/
theorem exact_subtype_burgosDeligneDiff :
    Function.Exact (LinearMap.ker (burgosDeligneDiff C)).subtype (burgosDeligneDiff C) := by
  rw [LinearMap.exact_iff, Submodule.range_subtype]

/-- Exactness at $\ker d$ for Burgos's differential $d_{\mathscr{D}} = -d d^c$:
$\widetilde{E} \xrightarrow{-d d^c} \ker d \xrightarrow{\pi_{\mathrm{BC}}} H_{\mathrm{BC}}(C)$. -/
theorem exact_burgosDeligneDiff_bottChernClass :
    Function.Exact (burgosDeligneDiff C) (bottChernClass C) := by
  rw [LinearMap.exact_iff, bottChernClass, Submodule.ker_mkQ,
    range_burgosDeligneDiff_eq_ddbarExactSubspace]

/-- Exactness at $\ker d$ for the positive Bott–Chern differential $+d d^c$:
$\widetilde{E} \xrightarrow{+d d^c} \ker d \xrightarrow{\pi_{\mathrm{BC}}} H_{\mathrm{BC}}(C)$. -/
theorem exact_ddbarQuot_bottChernClass :
    Function.Exact (ddbarQuot C) (bottChernClass C) := by
  rw [LinearMap.exact_iff, bottChernClass, Submodule.ker_mkQ, range_ddbarQuot_eq]

/-- Surjectivity at $H_{\mathrm{BC}}(C)$ at the right end of Burgos's four-term sequence. -/
theorem bottChernClass_surjective : Function.Surjective (bottChernClass C) :=
  Submodule.mkQ_surjective (ddbarExactSubspace C)

/-- Canonical linear isomorphism identifying the even-degree cohomology
$\ker d \mathbin{/\!/} \mathrm{im}(d_{\mathscr{D}})$ of Burgos's truncated Deligne complex with
Bott–Chern cohomology $H_{\mathrm{BC}}(C)$. -/
noncomputable def burgosEvenCohomologyEquiv :
    (ClosedFormSubspace C ⧸ LinearMap.range (burgosDeligneDiff C)) ≃ₗ[ℝ] BottChernCohomology C :=
  (exact_burgosDeligneDiff_bottChernClass C).linearEquivOfSurjective (bottChernClass_surjective C)

/-- Smooth / cohomological Burgos Green pair space $\ker d \times \widetilde{E}$ consisting of pairs
$(\omega, \widetilde{g})$ of a closed form $\omega$ and a Bott–Chern potential class
$\widetilde{g}$. -/
abbrev BurgosGreenPair : Type _ := ClosedFormSubspace C × BottChernQuotient C

/-- Principal Burgos Green pair $(d_{\mathscr{D}} \widetilde{g}, \widetilde{g}) =
(-d d^c \widetilde{g}, \widetilde{g})$ of a potential class $\widetilde{g} \in \widetilde{E}$. -/
def principalBurgosPair : BottChernQuotient C →ₗ[ℝ] BurgosGreenPair C :=
  (burgosDeligneDiff C).prod LinearMap.id

/-- Curvature defect $\omega - d_{\mathscr{D}} \widetilde{g} = \omega + d d^c \widetilde{g}$ in
$\ker d$, measuring deviation from the Green equation $-d d^c \widetilde{g} = \omega$. -/
def curvatureDefect : BurgosGreenPair C →ₗ[ℝ] ClosedFormSubspace C :=
  LinearMap.fst ℝ (ClosedFormSubspace C) (BottChernQuotient C) -
    (burgosDeligneDiff C).comp (LinearMap.snd ℝ (ClosedFormSubspace C) (BottChernQuotient C))

/-- Exactness of `principalBurgosPair` and `curvatureDefect`, characterizing principal Green pairs
as those with zero curvature defect. -/
theorem exact_principalBurgosPair_curvatureDefect :
    Function.Exact (principalBurgosPair C) (curvatureDefect C) := by
  intro P
  refine ⟨fun hP ↦ ⟨P.2, Prod.ext (sub_eq_zero.mp hP).symm rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact sub_self (burgosDeligneDiff C g)

end AlgebraicGeometry.Arakelov.BurgosGreen.BurgosDolbeaultComplex

namespace AlgebraicGeometry.Arakelov.BurgosGreen.BurgosDolbeaultComplex

/-! ### 4. Graded Differential Dolbeault Algebras and the Deligne–Burgos Product -/

/-- A $\mathbb{Z}/2\mathbb{Z}$-graded real differential Dolbeault algebra on a ring `A` over `ℝ`,
equipped with an algebra parity involution `parity` ($\sigma(x) = (-1)^{|x|} x$) with respect to
which $\partial$ and $\bar\partial$ are odd graded derivations. -/
structure DeligneDolbeaultAlgebra (A : Type*) [Ring A] [Algebra ℝ A]
    extends DeligneDolbeaultComplex A where
  /-- Degree parity involution $\sigma : A \to A$ acting as $+1$ on even forms and $-1$ on odd
  forms. -/
  parity : A →ₗ[ℝ] A
  /-- Involution law $\sigma \circ \sigma = \mathrm{id}_A$. -/
  parity_comp_parity : parity.comp parity = LinearMap.id
  /-- Evenness of the multiplicative identity: $\sigma(1) = 1$. -/
  parity_one : parity 1 = 1
  /-- Multiplicativity of parity: $\sigma(x y) = \sigma(x) \sigma(y)$. -/
  parity_mul : ∀ x y : A, parity (x * y) = parity x * parity y
  /-- Oddness of $\partial$: $\partial \circ \sigma = -\sigma \circ \partial$. -/
  dHol_comp_parity : dHol.comp parity = -parity.comp dHol
  /-- Oddness of $\bar\partial$: $\bar\partial \circ \sigma = -\sigma \circ \bar\partial$. -/
  dBar_comp_parity : dBar.comp parity = -parity.comp dBar
  /-- Graded Leibniz rule $\partial(x y) = (\partial x) y + \sigma(x) (\partial y)$. -/
  dHol_mul : ∀ x y : A, dHol (x * y) = dHol x * y + parity x * dHol y
  /-- Graded Leibniz rule $\bar\partial(x y) = (\bar\partial x) y + \sigma(x) (\bar\partial y)$. -/
  dBar_mul : ∀ x y : A, dBar (x * y) = dBar x * y + parity x * dBar y

variable {A : Type*} [Ring A] [Algebra ℝ A] (𝒟 : DeligneDolbeaultAlgebra A)

@[scoped simp] lemma parity_parity_apply (x : A) : 𝒟.parity (𝒟.parity x) = x :=
  LinearMap.congr_fun 𝒟.parity_comp_parity x
@[scoped simp] lemma parity_one_eq : 𝒟.parity 1 = 1 := 𝒟.parity_one
lemma dHol_parity_apply (x : A) : 𝒟.dHol (𝒟.parity x) = -𝒟.parity (𝒟.dHol x) :=
  LinearMap.congr_fun 𝒟.dHol_comp_parity x
lemma dBar_parity_apply (x : A) : 𝒟.dBar (𝒟.parity x) = -𝒟.parity (𝒟.dBar x) :=
  LinearMap.congr_fun 𝒟.dBar_comp_parity x
lemma parity_dHol_apply (x : A) : 𝒟.parity (𝒟.dHol x) = -𝒟.dHol (𝒟.parity x) :=
  neg_eq_iff_eq_neg.mp (dHol_parity_apply 𝒟 x).symm
lemma parity_dBar_apply (x : A) : 𝒟.parity (𝒟.dBar x) = -𝒟.dBar (𝒟.parity x) :=
  neg_eq_iff_eq_neg.mp (dBar_parity_apply 𝒟 x).symm
lemma parity_dHol_of_even {g : A} (hg : 𝒟.parity g = g) :
    𝒟.parity (𝒟.dHol g) = -𝒟.dHol g := by rw [parity_dHol_apply, hg]

/-- The Bott–Chern operator $d d^c$ preserves parity: $\sigma(d d^c x) = d d^c(\sigma x)$. -/
theorem parity_ddbar_apply (x : A) :
    𝒟.parity (ddbar 𝒟.toDeligneDolbeaultComplex x) =
      ddbar 𝒟.toDeligneDolbeaultComplex (𝒟.parity x) := by
  simp only [ddbar_apply, map_smul, parity_dHol_apply, parity_dBar_apply, map_neg, neg_neg]

/-- Holomorphic differential vanishes on the multiplicative unit: $\partial 1 = 0$. -/
@[scoped simp]
theorem dHol_one : 𝒟.dHol 1 = 0 := by
  have h := 𝒟.dHol_mul 1 1
  simp only [mul_one, parity_one_eq, one_mul] at h
  have hsub := congr_arg (· - 𝒟.dHol 1) h
  simpa only [sub_self, add_sub_cancel_right] using hsub.symm

/-- Antiholomorphic differential vanishes on the multiplicative unit: $\bar\partial 1 = 0$. -/
@[scoped simp]
theorem dBar_one : 𝒟.dBar 1 = 0 := by
  have h := 𝒟.dBar_mul 1 1
  simp only [mul_one, parity_one_eq, one_mul] at h
  have hsub := congr_arg (· - 𝒟.dBar 1) h
  simpa only [sub_self, add_sub_cancel_right] using hsub.symm

/-- Total differential satisfies the graded Leibniz rule
$d(x y) = (d x) y + \sigma(x) (d y)$. -/
theorem totalD_mul (x y : A) :
    totalD 𝒟.toDeligneDolbeaultComplex (x * y) =
      totalD 𝒟.toDeligneDolbeaultComplex x * y +
        𝒟.parity x * totalD 𝒟.toDeligneDolbeaultComplex y := by
  simp only [totalD_apply, 𝒟.dHol_mul, 𝒟.dBar_mul, add_mul, mul_add]
  abel

/-- Twisted real differential satisfies the graded Leibniz rule
$d^c(x y) = (d^c x) y + \sigma(x) (d^c y)$. -/
theorem dTwisted_mul (x y : A) :
    dTwisted 𝒟.toDeligneDolbeaultComplex (x * y) =
      dTwisted 𝒟.toDeligneDolbeaultComplex x * y +
        𝒟.parity x * dTwisted 𝒟.toDeligneDolbeaultComplex y := by
  simp only [dTwisted_apply, 𝒟.dHol_mul, 𝒟.dBar_mul, sub_mul, mul_sub]
  abel

/-- Subalgebra of biclosed forms $\{ \omega \in A \mid \partial \omega = 0 \land
\bar\partial \omega = 0 \}$. -/
def biclosedSubalgebra : Subalgebra ℝ A where
  carrier := {ω | 𝒟.dHol ω = 0 ∧ 𝒟.dBar ω = 0}
  mul_mem' {a b} ha hb :=
    ⟨by rw [𝒟.dHol_mul, ha.1, hb.1, zero_mul, mul_zero, add_zero],
      by rw [𝒟.dBar_mul, ha.2, hb.2, zero_mul, mul_zero, add_zero]⟩
  one_mem' := ⟨dHol_one 𝒟, dBar_one 𝒟⟩
  add_mem' {a b} ha hb :=
    ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨map_zero 𝒟.dHol, map_zero 𝒟.dBar⟩
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨by rw [map_smul, dHol_one, smul_zero], by rw [map_smul, dBar_one, smul_zero]⟩

/-- Right multiplication of a Dolbeault coboundary $\partial u + \bar\partial v$ by a biclosed
form $\omega$ stays in $\mathrm{im}\,\partial + \mathrm{im}\,\bar\partial$. -/
theorem mul_mem_dolbeaultCoboundary_of_biclosed_right {h ω : A}
    (hh : h ∈ dolbeaultCoboundary 𝒟.toDeligneDolbeaultComplex)
    (hHol : 𝒟.dHol ω = 0) (hBar : 𝒟.dBar ω = 0) :
    h * ω ∈ dolbeaultCoboundary 𝒟.toDeligneDolbeaultComplex := by
  rw [dolbeaultCoboundary, Submodule.add_eq_sup, Submodule.mem_sup] at hh ⊢
  rcases hh with ⟨y₁, ⟨u, rfl⟩, y₂, ⟨v, rfl⟩, rfl⟩
  refine ⟨𝒟.dHol (u * ω), ⟨u * ω, rfl⟩, 𝒟.dBar (v * ω), ⟨v * ω, rfl⟩, ?_⟩
  rw [𝒟.dHol_mul, 𝒟.dBar_mul, hHol, hBar, mul_zero, mul_zero, add_zero, add_zero, add_mul]

/-- Well-defined Deligne–Burgos right multiplication $([g], \omega) \mapsto [g \cdot \omega]$ on
`BottChernQuotient` by a biclosed form $\omega$. -/
def mulBiclosedRight (ω : biclosedSubalgebra 𝒟) :
    BottChernQuotient 𝒟.toDeligneDolbeaultComplex →ₗ[ℝ]
      BottChernQuotient 𝒟.toDeligneDolbeaultComplex :=
  Submodule.mapQ (dolbeaultCoboundary 𝒟.toDeligneDolbeaultComplex)
    (dolbeaultCoboundary 𝒟.toDeligneDolbeaultComplex) (LinearMap.mulRight ℝ ω.1)
    fun _ hx ↦ mul_mem_dolbeaultCoboundary_of_biclosed_right 𝒟 hx ω.2.1 ω.2.2

@[scoped simp]
lemma mulBiclosedRight_bottChernMk (ω : biclosedSubalgebra 𝒟) (g : A) :
    mulBiclosedRight 𝒟 ω (bottChernMk 𝒟.toDeligneDolbeaultComplex g) =
      bottChernMk 𝒟.toDeligneDolbeaultComplex (g * ω.1) := rfl

/-- Associativity $([g] \bullet \omega_1) \bullet \omega_2 = [g] \bullet (\omega_1 \omega_2)$ of
Deligne–Burgos right multiplication by biclosed forms. -/
theorem mulBiclosedRight_mul (ω₁ ω₂ : biclosedSubalgebra 𝒟) :
    (mulBiclosedRight 𝒟 ω₂).comp (mulBiclosedRight 𝒟 ω₁) = mulBiclosedRight 𝒟 (ω₁ * ω₂) := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨g, rfl⟩ := bottChernMk_surjective 𝒟.toDeligneDolbeaultComplex q
  simp only [LinearMap.comp_apply, mulBiclosedRight_bottChernMk, Subalgebra.coe_mul, mul_assoc]

/-- Right multiplication by a biclosed form $\omega$ commutes with $d d^c$:
$d d^c(g \cdot \omega) = (d d^c g) \cdot \omega$. -/
theorem ddbar_mul_of_biclosed_right (g : A) {ω : A}
    (hHol : 𝒟.dHol ω = 0) (hBar : 𝒟.dBar ω = 0) :
    ddbar 𝒟.toDeligneDolbeaultComplex (g * ω) = ddbar 𝒟.toDeligneDolbeaultComplex g * ω := by
  simp only [ddbar_apply, 𝒟.dBar_mul, hBar, mul_zero, add_zero, 𝒟.dHol_mul, hHol, smul_mul_assoc]

/-- Leibniz compatibility of Burgos's differential $d_{\mathscr{D}} = -d d^c$ with right
multiplication by a biclosed form $\omega$:
$d_{\mathscr{D}}([g] \bullet \omega) = d_{\mathscr{D}}([g]) \cdot \omega$. -/
theorem burgosDeligneDiff_mulBiclosedRight (ω : biclosedSubalgebra 𝒟)
    (q : BottChernQuotient 𝒟.toDeligneDolbeaultComplex) :
    (burgosDeligneDiff 𝒟.toDeligneDolbeaultComplex (mulBiclosedRight 𝒟 ω q) : A) =
      (burgosDeligneDiff 𝒟.toDeligneDolbeaultComplex q : A) * ω.1 := by
  obtain ⟨g, rfl⟩ := bottChernMk_surjective 𝒟.toDeligneDolbeaultComplex q
  simp only [mulBiclosedRight_bottChernMk, burgosDeligneDiff_bottChernMk, NegMemClass.coe_neg,
    coe_ddbarToClosed_apply, neg_mul]
  rw [ddbar_mul_of_biclosed_right 𝒟 g ω.2.1 ω.2.2]

/-- Explicit Dolbeault coboundary decomposition for $g_1 \cdot d d^c g_2 - (d d^c g_1) \cdot g_2$
whenever $g_1 \in A$ has even parity ($\sigma g_1 = g_1$):
$g_1 \cdot d d^c g_2 - (d d^c g_1) \cdot g_2 =
\partial(-2 g_1 \cdot \bar\partial g_2) + \bar\partial(-2 (\partial g_1) \cdot g_2)$. -/
theorem mul_ddbar_sub_ddbar_mul_eq {g₁ : A} (hg₁ : 𝒟.parity g₁ = g₁) (g₂ : A) :
    g₁ * ddbar 𝒟.toDeligneDolbeaultComplex g₂ - ddbar 𝒟.toDeligneDolbeaultComplex g₁ * g₂ =
      𝒟.dHol ((-2 : ℝ) • (g₁ * 𝒟.dBar g₂)) + 𝒟.dBar ((-2 : ℝ) • (𝒟.dHol g₁ * g₂)) := by
  have h1 : 𝒟.dHol (g₁ * 𝒟.dBar g₂) = 𝒟.dHol g₁ * 𝒟.dBar g₂ + g₁ * 𝒟.dHol (𝒟.dBar g₂) := by
    rw [𝒟.dHol_mul, hg₁]
  have h2 : 𝒟.dBar (𝒟.dHol g₁ * g₂) =
      -(𝒟.dHol (𝒟.dBar g₁) * g₂) - 𝒟.dHol g₁ * 𝒟.dBar g₂ := by
    rw [𝒟.dBar_mul, dBar_dHol_apply 𝒟.toDeligneDolbeaultComplex, parity_dHol_of_even 𝒟 hg₁,
      neg_mul, neg_mul, sub_eq_add_neg]
  rw [map_smul, map_smul, h1, h2, ← smul_add]
  have hcancel :
      𝒟.dHol g₁ * 𝒟.dBar g₂ + g₁ * 𝒟.dHol (𝒟.dBar g₂) +
          (-(𝒟.dHol (𝒟.dBar g₁) * g₂) - 𝒟.dHol g₁ * 𝒟.dBar g₂) =
        g₁ * 𝒟.dHol (𝒟.dBar g₂) - 𝒟.dHol (𝒟.dBar g₁) * g₂ := by
    abel
  rw [hcancel, smul_sub, ← mul_smul_comm, ← smul_mul_assoc]
  rfl

/-- Difference $g_1 \cdot d d^c g_2 - (d d^c g_1) \cdot g_2$ lies in
$\mathrm{im}\,\partial + \mathrm{im}\,\bar\partial$ for every even element $g_1$. -/
theorem mul_ddbar_sub_ddbar_mul_mem_dolbeaultCoboundary {g₁ : A} (hg₁ : 𝒟.parity g₁ = g₁)
    (g₂ : A) :
    g₁ * ddbar 𝒟.toDeligneDolbeaultComplex g₂ - ddbar 𝒟.toDeligneDolbeaultComplex g₁ * g₂ ∈
      dolbeaultCoboundary 𝒟.toDeligneDolbeaultComplex := by
  rw [mul_ddbar_sub_ddbar_mul_eq 𝒟 hg₁ g₂, dolbeaultCoboundary, Submodule.add_eq_sup]
  exact add_mem (Submodule.mem_sup_left ⟨(-2 : ℝ) • (g₁ * 𝒟.dBar g₂), rfl⟩)
    (Submodule.mem_sup_right ⟨(-2 : ℝ) • (𝒟.dHol g₁ * g₂), rfl⟩)

/-- Fundamental Deligne–Burgos symmetry $[g_1 \cdot d d^c g_2] = [d d^c g_1 \cdot g_2]$ in
`BottChernQuotient` whenever $g_1$ has even parity. -/
theorem bottChernMk_mul_ddbar_eq_ddbar_mul {g₁ : A} (hg₁ : 𝒟.parity g₁ = g₁) (g₂ : A) :
    bottChernMk 𝒟.toDeligneDolbeaultComplex (g₁ * ddbar 𝒟.toDeligneDolbeaultComplex g₂) =
      bottChernMk 𝒟.toDeligneDolbeaultComplex (ddbar 𝒟.toDeligneDolbeaultComplex g₁ * g₂) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (mul_ddbar_sub_ddbar_mul_mem_dolbeaultCoboundary 𝒟 hg₁ g₂)

end AlgebraicGeometry.Arakelov.BurgosGreen.BurgosDolbeaultComplex

namespace AlgebraicGeometry.Arakelov.BurgosGreen.BurgosDolbeaultComplex

/-- Binary product of two $\mathbb{Z}/2\mathbb{Z}$-graded real Dolbeault differential algebras. -/
def prodDolbeaultAlgebra {A₁ A₂ : Type*} [Ring A₁] [Algebra ℝ A₁] [Ring A₂] [Algebra ℝ A₂]
    (𝒟₁ : DeligneDolbeaultAlgebra A₁) (𝒟₂ : DeligneDolbeaultAlgebra A₂) :
    DeligneDolbeaultAlgebra (A₁ × A₂) where
  __ := prod 𝒟₁.toDeligneDolbeaultComplex 𝒟₂.toDeligneDolbeaultComplex
  parity := 𝒟₁.parity.prodMap 𝒟₂.parity
  parity_comp_parity :=
    LinearMap.ext fun x ↦ Prod.ext (parity_parity_apply 𝒟₁ x.1) (parity_parity_apply 𝒟₂ x.2)
  parity_one := Prod.ext 𝒟₁.parity_one 𝒟₂.parity_one
  parity_mul x y := Prod.ext (𝒟₁.parity_mul x.1 y.1) (𝒟₂.parity_mul x.2 y.2)
  dHol_comp_parity :=
    LinearMap.ext fun x ↦ Prod.ext (dHol_parity_apply 𝒟₁ x.1) (dHol_parity_apply 𝒟₂ x.2)
  dBar_comp_parity :=
    LinearMap.ext fun x ↦ Prod.ext (dBar_parity_apply 𝒟₁ x.1) (dBar_parity_apply 𝒟₂ x.2)
  dHol_mul x y := Prod.ext (𝒟₁.dHol_mul x.1 y.1) (𝒟₂.dHol_mul x.2 y.2)
  dBar_mul x y := Prod.ext (𝒟₁.dBar_mul x.1 y.1) (𝒟₂.dBar_mul x.2 y.2)

/-- A $\mathbb{Z}/2\mathbb{Z}$-graded real Dolbeault differential complex on `M`, equipped with a
linear involution `grading` ($J^2 = \mathrm{id}_M$) anticommuting with $\partial$ and
$\bar\partial$. -/
structure GradedDolbeaultComplex (M : Type*) [AddCommGroup M] [Module ℝ M]
    extends DeligneDolbeaultComplex M where
  /-- Degree parity involution $J : M \to M$ on the underlying vector space. -/
  grading : M →ₗ[ℝ] M
  /-- Involution identity $J \circ J = \mathrm{id}_M$. -/
  grading_comp_grading : grading.comp grading = LinearMap.id
  /-- Oddness of $\partial$: $\partial \circ J = -J \circ \partial$. -/
  dHol_comp_grading : dHol.comp grading = -grading.comp dHol
  /-- Oddness of $\bar\partial$: $\bar\partial \circ J = -J \circ \bar\partial$. -/
  dBar_comp_grading : dBar.comp grading = -grading.comp dBar

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (G : GradedDolbeaultComplex M)

lemma grading_grading_apply (x : M) : G.grading (G.grading x) = x :=
  LinearMap.congr_fun G.grading_comp_grading x
lemma grading_dHol_apply (x : M) : G.grading (G.dHol x) = -G.dHol (G.grading x) :=
  neg_eq_iff_eq_neg.mp (LinearMap.congr_fun G.dHol_comp_grading x).symm
lemma grading_dBar_apply (x : M) : G.grading (G.dBar x) = -G.dBar (G.grading x) :=
  neg_eq_iff_eq_neg.mp (LinearMap.congr_fun G.dBar_comp_grading x).symm

/-- Conjugation parity involution $T \mapsto J \circ T \circ J$ on `Module.End ℝ M`. -/
def endParity : Module.End ℝ M →ₗ[ℝ] Module.End ℝ M where
  toFun T := G.grading.comp (T.comp G.grading)
  map_add' T S := LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' r T := LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Super-commutator holomorphic differential $D_{\partial}(T) = \partial \circ T -
(J \circ T \circ J) \circ \partial$ on `Module.End ℝ M`. -/
def endDHol : Module.End ℝ M →ₗ[ℝ] Module.End ℝ M where
  toFun T := G.dHol.comp T - (endParity G T).comp G.dHol
  map_add' T S := by
    rw [map_add, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' r T := by
    rw [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub, RingHom.id_apply]

/-- Super-commutator antiholomorphic differential $D_{\bar\partial}(T) = \bar\partial \circ T -
(J \circ T \circ J) \circ \bar\partial$ on `Module.End ℝ M`. -/
def endDBar : Module.End ℝ M →ₗ[ℝ] Module.End ℝ M where
  toFun T := G.dBar.comp T - (endParity G T).comp G.dBar
  map_add' T S := by
    rw [map_add, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' r T := by
    rw [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub, RingHom.id_apply]

lemma endParity_endParity_apply (T : Module.End ℝ M) :
    endParity G (endParity G T) = T :=
  LinearMap.ext fun x ↦ by
    simp only [endParity, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      grading_grading_apply]

lemma endDHol_endParity_apply (T : Module.End ℝ M) :
    endDHol G (endParity G T) = -endParity G (endDHol G T) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [endDHol, endParity, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.neg_apply, map_sub, grading_grading_apply, grading_dHol_apply,
    map_neg]
  abel

lemma endDBar_endParity_apply (T : Module.End ℝ M) :
    endDBar G (endParity G T) = -endParity G (endDBar G T) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [endDBar, endParity, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.neg_apply, map_sub, grading_grading_apply, grading_dBar_apply,
    map_neg]
  abel

/-- Canonical internal graded endomorphism `DeligneDolbeaultAlgebra` structure on `Module.End ℝ M`
associated to any `GradedDolbeaultComplex M`. -/
def endDolbeaultAlgebra : DeligneDolbeaultAlgebra (Module.End ℝ M) where
  dHol := endDHol G
  dBar := endDBar G
  dHol_comp_dHol := by
    have hHol2 : ∀ y : M, G.dHol (G.dHol y) = 0 := dHol_dHol_apply G.toDeligneDolbeaultComplex
    refine LinearMap.ext fun T ↦ LinearMap.ext fun x ↦ ?_
    have hp : endParity G (endDHol G T) = -endDHol G (endParity G T) :=
      neg_eq_iff_eq_neg.mp (endDHol_endParity_apply G T).symm
    change G.dHol ((endDHol G T) x) - (endParity G (endDHol G T)) (G.dHol x) = 0
    rw [hp]
    simp only [endDHol, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, map_sub, hHol2, endParity_endParity_apply,
      map_zero]
    abel
  dBar_comp_dBar := by
    have hBar2 : ∀ y : M, G.dBar (G.dBar y) = 0 := dBar_dBar_apply G.toDeligneDolbeaultComplex
    refine LinearMap.ext fun T ↦ LinearMap.ext fun x ↦ ?_
    have hp : endParity G (endDBar G T) = -endDBar G (endParity G T) :=
      neg_eq_iff_eq_neg.mp (endDBar_endParity_apply G T).symm
    change G.dBar ((endDBar G T) x) - (endParity G (endDBar G T)) (G.dBar x) = 0
    rw [hp]
    simp only [endDBar, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, map_sub, hBar2, endParity_endParity_apply,
      map_zero]
    abel
  dHol_comp_dBar_add_dBar_comp_dHol := by
    have hAnti : ∀ y : M, G.dBar (G.dHol y) = -G.dHol (G.dBar y) :=
      dBar_dHol_apply G.toDeligneDolbeaultComplex
    refine LinearMap.ext fun T ↦ LinearMap.ext fun x ↦ ?_
    have hpHol : endParity G (endDHol G T) = -endDHol G (endParity G T) :=
      neg_eq_iff_eq_neg.mp (endDHol_endParity_apply G T).symm
    have hpBar : endParity G (endDBar G T) = -endDBar G (endParity G T) :=
      neg_eq_iff_eq_neg.mp (endDBar_endParity_apply G T).symm
    change (G.dHol ((endDBar G T) x) - (endParity G (endDBar G T)) (G.dHol x)) +
      (G.dBar ((endDHol G T) x) - (endParity G (endDHol G T)) (G.dBar x)) = 0
    rw [hpHol, hpBar]
    simp only [endDHol, endDBar, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, map_sub, endParity_endParity_apply, hAnti, map_neg]
    abel
  parity := endParity G
  parity_comp_parity := LinearMap.ext (endParity_endParity_apply G)
  parity_one := LinearMap.ext fun x ↦ grading_grading_apply G x
  parity_mul T S := LinearMap.ext fun x ↦ by
    change G.grading (T (S (G.grading x))) = G.grading (T (G.grading (G.grading (S (G.grading x)))))
    rw [grading_grading_apply]
  dHol_comp_parity := LinearMap.ext (endDHol_endParity_apply G)
  dBar_comp_parity := LinearMap.ext (endDBar_endParity_apply G)
  dHol_mul T S := LinearMap.ext fun x ↦ by
    change G.dHol (T (S x)) - G.grading (T (S (G.grading (G.dHol x)))) =
      (G.dHol (T (S x)) - G.grading (T (G.grading (G.dHol (S x))))) +
        G.grading (T (G.grading (G.dHol (S x) - G.grading (S (G.grading (G.dHol x))))))
    simp only [map_sub, grading_grading_apply]
    abel
  dBar_mul T S := LinearMap.ext fun x ↦ by
    change G.dBar (T (S x)) - G.grading (T (S (G.grading (G.dBar x)))) =
      (G.dBar (T (S x)) - G.grading (T (G.grading (G.dBar (S x))))) +
        G.grading (T (G.grading (G.dBar (S x) - G.grading (S (G.grading (G.dBar x))))))
    simp only [map_sub, grading_grading_apply]
    abel

end AlgebraicGeometry.Arakelov.BurgosGreen.BurgosDolbeaultComplex

namespace AlgebraicGeometry.Arakelov.BurgosGreen.BurgosDolbeaultComplex

/-! ### 5. Concrete Unconditional Realizations and Sharpness Counterexamples -/

/-- Holomorphic operator $\partial$ on the 4-dimensional bidegree model $\mathbb{R}^4$ spanned by
$e_0 = z \bar{z}$, $e_1 = \bar{z}\,dz$, $e_2 = z\,d\bar{z}$, and $e_3 = dz \wedge d\bar{z}$. -/
def complexLineDHol : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi fun i ↦
    if i = 1 then LinearMap.proj 0 else if i = 3 then LinearMap.proj 2 else 0

/-- Antiholomorphic operator $\bar\partial$ on the 4-dimensional bidegree model $\mathbb{R}^4$,
sending $e_0 \mapsto e_2$ and $e_1 \mapsto -e_3$. -/
def complexLineDBar : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi fun i ↦
    if i = 2 then LinearMap.proj 0 else if i = 3 then -LinearMap.proj 1 else 0

/-- Concrete unconditional 4-dimensional real Dolbeault complex on $\mathbb{C}^1$ with explicit
non-zero $\partial$, $\bar\partial$, and $d d^c$. -/
def complexLineBidegreeModel : DeligneDolbeaultComplex (Fin 4 → ℝ) where
  dHol := complexLineDHol
  dBar := complexLineDBar
  dHol_comp_dHol := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  dBar_comp_dBar := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · exact neg_zero
    · omega
  dHol_comp_dBar_add_dBar_comp_dHol := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact add_zero 0
    · exact add_zero 0
    · exact add_zero 0
    · exact add_neg_cancel (x 0)
    · omega

/-- Total-degree parity grading on `complexLineBidegreeModel` acting as $+1$ in bidegrees
$(0,0), (1,1)$ and $-1$ in bidegrees $(1,0), (0,1)$. -/
def complexLineGradedComplex : GradedDolbeaultComplex (Fin 4 → ℝ) where
  __ := complexLineBidegreeModel
  grading := LinearMap.pi fun i ↦
    if i = 0 then LinearMap.proj 0
    else if i = 1 then -LinearMap.proj 1
    else if i = 2 then -LinearMap.proj 2
    else LinearMap.proj 3
  grading_comp_grading := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · rfl
    · exact neg_neg (x 1)
    · exact neg_neg (x 2)
    · rfl
    · omega
  dHol_comp_grading := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact neg_zero.symm
    · exact (neg_neg (x 0)).symm
    · exact (neg_neg 0).symm
    · rfl
    · omega
  dBar_comp_grading := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact neg_zero.symm
    · exact (neg_neg 0).symm
    · exact (neg_neg (x 0)).symm
    · rfl
    · omega

/-- Concrete 16-dimensional graded endomorphism `DeligneDolbeaultAlgebra` on `Fin 4 → ℝ`. -/
def complexLineEndAlgebra : DeligneDolbeaultAlgebra (Module.End ℝ (Fin 4 → ℝ)) :=
  endDolbeaultAlgebra complexLineGradedComplex

/-- Non-vanishing of $\partial$, $\bar\partial$, and $d d^c$ on `complexLineBidegreeModel`. -/
theorem complexLineBidegree_ddbar_ne_zero :
    complexLineBidegreeModel.dHol ≠ 0 ∧
      complexLineBidegreeModel.dBar ≠ 0 ∧
        ddbar complexLineBidegreeModel ≠ 0 := by
  let e0 : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congr_fun (LinearMap.congr_fun h e0) 1
    change (1 : ℝ) = 0 at h1
    norm_num at h1
  · intro h
    have h2 := congr_fun (LinearMap.congr_fun h e0) 2
    change (1 : ℝ) = 0 at h2
    norm_num at h2
  · intro h
    have h3 := congr_fun (LinearMap.congr_fun h e0) 3
    change (-2 : ℝ) * 1 = 0 at h3
    norm_num at h3

/-- Strict inclusion $\mathrm{im}\,\partial \cap \mathrm{im}\,\bar\partial < \mathrm{im}\,\partial +
\mathrm{im}\,\bar\partial$ witnessed on `complexLineBidegreeModel`. -/
theorem complexLineBidegree_strict_coboundary :
    LinearMap.range complexLineBidegreeModel.dHol ⊓
        LinearMap.range complexLineBidegreeModel.dBar <
      dolbeaultCoboundary complexLineBidegreeModel := by
  refine lt_of_le_of_ne (range_dHol_inf_range_dBar_le_dolbeaultCoboundary complexLineBidegreeModel)
    ?_
  intro heq
  let e0 : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 4 → ℝ := complexLineBidegreeModel.dHol e0
  have he1_cob : e1 ∈ dolbeaultCoboundary complexLineBidegreeModel :=
    Submodule.mem_sup_left ⟨e0, rfl⟩
  rw [← heq] at he1_cob
  rcases he1_cob.2 with ⟨v, hv⟩
  have hv1 := congr_fun hv 1
  change (0 : ℝ) = 1 at hv1
  norm_num at hv1

/-- Concrete non-zero principal Burgos Green pair on `complexLineBidegreeModel`. -/
def complexLineGreenPair : BurgosGreenPair complexLineBidegreeModel :=
  principalBurgosPair complexLineBidegreeModel
    (bottChernMk complexLineBidegreeModel fun i ↦ if i = 0 then 1 else 0)

/-- The concrete Burgos Green pair `complexLineGreenPair` has non-zero closed $(1,1)$-form and zero
curvature defect. -/
theorem complexLineGreenPair_nonvacuous :
    complexLineGreenPair.1 ≠ 0 ∧
      curvatureDefect complexLineBidegreeModel complexLineGreenPair = 0 := by
  refine ⟨?_, sub_self _⟩
  intro h0
  have h3 := congr_fun (congr_arg Subtype.val h0) 3
  change -((-2 : ℝ) * 1) = 0 at h3
  norm_num at h3

/-- Non-vanishing of $d d^c$ on an explicit even element of `complexLineEndAlgebra`. -/
theorem complexLineEndAlgebra_ddbar_ne_zero :
    ∃ T : Module.End ℝ (Fin 4 → ℝ),
      complexLineEndAlgebra.parity T = T ∧
        ddbar complexLineEndAlgebra.toDeligneDolbeaultComplex T ≠ 0 := by
  let T : Module.End ℝ (Fin 4 → ℝ) :=
    LinearMap.pi fun i ↦ if i = 0 then LinearMap.proj 3 else 0
  have hT : complexLineEndAlgebra.parity T = T := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · rfl
    · exact neg_zero
    · exact neg_zero
    · rfl
    · omega
  refine ⟨T, hT, ?_⟩
  intro h0
  let e3 : Fin 4 → ℝ := fun i ↦ if i = 3 then 1 else 0
  have hval := congr_fun (LinearMap.congr_fun h0 e3) 3
  simp only [ddbar_apply, complexLineEndAlgebra, endDolbeaultAlgebra, endDHol, endDBar, endParity,
    complexLineGradedComplex, complexLineBidegreeModel, complexLineDHol, complexLineDBar, T, e3,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hval
  norm_num at hval

/-- Carrier of the $(1 + 4n^2)$-dimensional sesquilinear polynomial Dolbeault space on
$\mathbb{C}^n$, storing $(c_0, q, \alpha, \beta, \omega)$ where $q$ is the quadratic potential
matrix, $\alpha, \beta$ are $(1,0)$- and $(0,1)$-coefficient matrices, and $\omega$ is a constant
$(1,1)$-form matrix. -/
abbrev PolynomialDolbeaultSpace (n : ℕ) : Type :=
  ℝ × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)

/-- Unconditional polynomial Levi–Hessian Dolbeault complex on $\mathbb{C}^n$ in arbitrary
dimension $n \ge 0$, where $d d^c$ computes $-2$ times the complex Hessian matrix. -/
def polynomialDolbeaultComplex (n : ℕ) : DeligneDolbeaultComplex (PolynomialDolbeaultSpace n) where
  dHol :=
    { toFun x := (0, 0, x.2.1, 0, x.2.2.2.1)
      map_add' _ _ := Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm
        (Prod.ext rfl (Prod.ext (add_zero 0).symm rfl)))
      map_smul' r _ := Prod.ext (smul_zero r).symm (Prod.ext (smul_zero r).symm
        (Prod.ext rfl (Prod.ext (smul_zero r).symm rfl))) }
  dBar :=
    { toFun x := (0, 0, 0, x.2.1, -x.2.2.1)
      map_add' x y := Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm
        (Prod.ext (add_zero 0).symm (Prod.ext rfl (neg_add x.2.2.1 y.2.2.1))))
      map_smul' r x := Prod.ext (smul_zero r).symm (Prod.ext (smul_zero r).symm
        (Prod.ext (smul_zero r).symm (Prod.ext rfl (smul_neg r x.2.2.1).symm))) }
  dHol_comp_dHol := LinearMap.ext fun _ ↦ rfl
  dBar_comp_dBar := LinearMap.ext fun _ ↦
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl neg_zero)))
  dHol_comp_dBar_add_dBar_comp_dHol := LinearMap.ext fun x ↦
    Prod.ext (add_zero 0) (Prod.ext (add_zero 0)
      (Prod.ext (add_zero 0) (Prod.ext (add_zero 0) (add_neg_cancel x.2.1))))

/-- Graded enhancement of `polynomialDolbeaultComplex n` acting by $+1$ on $(0,0)$ and $(1,1)$
components and $-1$ on $(1,0)$ and $(0,1)$ components. -/
def polynomialGradedComplex (n : ℕ) : GradedDolbeaultComplex (PolynomialDolbeaultSpace n) where
  __ := polynomialDolbeaultComplex n
  grading :=
    { toFun x := (x.1, x.2.1, -x.2.2.1, -x.2.2.2.1, x.2.2.2.2)
      map_add' x y := Prod.ext rfl (Prod.ext rfl (Prod.ext (neg_add x.2.2.1 y.2.2.1)
        (Prod.ext (neg_add x.2.2.2.1 y.2.2.2.1) rfl)))
      map_smul' r x := Prod.ext rfl (Prod.ext rfl (Prod.ext (smul_neg r x.2.2.1).symm
        (Prod.ext (smul_neg r x.2.2.2.1).symm rfl))) }
  grading_comp_grading := LinearMap.ext fun x ↦
    Prod.ext rfl (Prod.ext rfl (Prod.ext (neg_neg x.2.2.1) (Prod.ext (neg_neg x.2.2.2.1) rfl)))
  dHol_comp_grading := LinearMap.ext fun x ↦
    Prod.ext neg_zero.symm (Prod.ext neg_zero.symm
      (Prod.ext (neg_neg x.2.1).symm (Prod.ext (neg_neg 0).symm rfl)))
  dBar_comp_grading := LinearMap.ext fun x ↦
    Prod.ext neg_zero.symm (Prod.ext neg_zero.symm
      (Prod.ext (neg_neg 0).symm (Prod.ext (neg_neg x.2.1).symm rfl)))

/-- Multivariable graded endomorphism `DeligneDolbeaultAlgebra` on `PolynomialDolbeaultSpace n`
for arbitrary dimension $n \ge 0$. -/
def polynomialEndAlgebra (n : ℕ) :
    DeligneDolbeaultAlgebra (Module.End ℝ (PolynomialDolbeaultSpace n)) :=
  endDolbeaultAlgebra (polynomialGradedComplex n)

/-- Concrete 17-dimensional plane polynomial Dolbeault complex (`n = 2`). -/
def planePolynomialDolbeaultComplex : DeligneDolbeaultComplex (PolynomialDolbeaultSpace 2) :=
  polynomialDolbeaultComplex 2

/-- Concrete 17-dimensional plane graded polynomial Dolbeault complex (`n = 2`). -/
def planePolynomialGradedComplex : GradedDolbeaultComplex (PolynomialDolbeaultSpace 2) :=
  polynomialGradedComplex 2

/-- Concrete graded endomorphism `DeligneDolbeaultAlgebra` on `PolynomialDolbeaultSpace 2`. -/
def planePolynomialEndAlgebra :
    DeligneDolbeaultAlgebra (Module.End ℝ (PolynomialDolbeaultSpace 2)) :=
  polynomialEndAlgebra 2

/-- Polynomial $\partial\bar\partial$-lemma in arbitrary dimension $n$: every constant $(1,1)$-form
$(0, 0, 0, 0, \omega)$ on $\mathbb{C}^n$ lies in $\mathrm{im}(d d^c)$. -/
theorem polynomialDolbeault_ddbar_surjective_bideg (n : ℕ) (ω : Fin n → Fin n → ℝ) :
    ((0, 0, 0, 0, ω) : PolynomialDolbeaultSpace n) ∈
      LinearMap.range (ddbar (polynomialDolbeaultComplex n)) := by
  refine ⟨(0, (-2⁻¹ : ℝ) • ω, 0, 0, 0), ?_⟩
  refine Prod.ext (smul_zero (-2 : ℝ)) (Prod.ext (smul_zero (-2 : ℝ))
    (Prod.ext (smul_zero (-2 : ℝ)) (Prod.ext (smul_zero (-2 : ℝ)) ?_)))
  funext j k
  change (-2 : ℝ) * ((-2⁻¹ : ℝ) * ω j k) = ω j k
  ring

/-- For every dimension $n \ge 1$, the Bott–Chern operator on `polynomialDolbeaultComplex n` is
non-zero, and constant potentials witness $\mathrm{dolbeaultCoboundary} < \ker(d d^c)$. -/
theorem polynomialDolbeault_ddbar_ne_zero {n : ℕ} (hn : 0 < n) :
    ddbar (polynomialDolbeaultComplex n) ≠ 0 ∧
      dolbeaultCoboundary (polynomialDolbeaultComplex n) <
        LinearMap.ker (ddbar (polynomialDolbeaultComplex n)) := by
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨?_, ?_⟩
  · intro h0
    let p : PolynomialDolbeaultSpace n := (0, fun _ _ ↦ 1, 0, 0, 0)
    have hp := congr_fun (congr_fun
      (congr_arg (fun z : PolynomialDolbeaultSpace n ↦ z.2.2.2.2) (LinearMap.congr_fun h0 p)) i0) i0
    change (-2 : ℝ) * 1 = 0 at hp
    norm_num at hp
  · refine lt_of_le_of_ne (dolbeaultCoboundary_le_ker_ddbar (polynomialDolbeaultComplex n)) ?_
    intro heq
    let c1 : PolynomialDolbeaultSpace n := (1, 0, 0, 0, 0)
    have hc1_ker : c1 ∈ LinearMap.ker (ddbar (polynomialDolbeaultComplex n)) := by
      rw [LinearMap.mem_ker]
      exact Prod.ext (smul_zero (-2 : ℝ)) (Prod.ext (smul_zero (-2 : ℝ))
        (Prod.ext (smul_zero (-2 : ℝ)) (Prod.ext (smul_zero (-2 : ℝ)) (smul_zero (-2 : ℝ)))))
    rw [← heq, dolbeaultCoboundary, Submodule.add_eq_sup, Submodule.mem_sup] at hc1_ker
    rcases hc1_ker with ⟨y₁, ⟨u, rfl⟩, y₂, ⟨v, rfl⟩, huv⟩
    have hconst := congr_arg Prod.fst huv
    change (0 : ℝ) + 0 = 1 at hconst
    norm_num at hconst

/-- In every complex dimension $n \ge 1$, `polynomialEndAlgebra n` admits even elements $g_1, g_2$
with $g_1 \cdot d d^c g_2 \neq 0$ satisfying the Deligne–Burgos symmetry
$[g_1 \cdot d d^c g_2] = [d d^c g_1 \cdot g_2]$. -/
theorem polynomialEndAlgebra_nontrivial_symmetry {n : ℕ} (hn : 0 < n) :
    ∃ g₁ g₂ : Module.End ℝ (PolynomialDolbeaultSpace n),
      (polynomialEndAlgebra n).parity g₁ = g₁ ∧
        g₁ * ddbar (polynomialEndAlgebra n).toDeligneDolbeaultComplex g₂ ≠ 0 ∧
          bottChernMk (polynomialEndAlgebra n).toDeligneDolbeaultComplex
              (g₁ * ddbar (polynomialEndAlgebra n).toDeligneDolbeaultComplex g₂) =
            bottChernMk (polynomialEndAlgebra n).toDeligneDolbeaultComplex
              (ddbar (polynomialEndAlgebra n).toDeligneDolbeaultComplex g₁ * g₂) := by
  let i0 : Fin n := ⟨0, hn⟩
  let g₁ : Module.End ℝ (PolynomialDolbeaultSpace n) :=
    { toFun x := (0, 0, 0, 0, x.2.2.2.2)
      map_add' _ _ := Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm
        (Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm rfl)))
      map_smul' r _ := Prod.ext (smul_zero r).symm (Prod.ext (smul_zero r).symm
        (Prod.ext (smul_zero r).symm (Prod.ext (smul_zero r).symm rfl))) }
  let g₂ : Module.End ℝ (PolynomialDolbeaultSpace n) :=
    { toFun x := (0, x.2.2.2.2, 0, 0, 0)
      map_add' _ _ := Prod.ext (add_zero 0).symm (Prod.ext rfl
        (Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm (add_zero 0).symm)))
      map_smul' r _ := Prod.ext (smul_zero r).symm (Prod.ext rfl
        (Prod.ext (smul_zero r).symm (Prod.ext (smul_zero r).symm (smul_zero r).symm))) }
  have hg₁ : (polynomialEndAlgebra n).parity g₁ = g₁ := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [polynomialEndAlgebra, endDolbeaultAlgebra, endParity, polynomialGradedComplex, g₁,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, neg_zero]
  refine ⟨g₁, g₂, hg₁, ?_,
    bottChernMk_mul_ddbar_eq_ddbar_mul (polynomialEndAlgebra n) hg₁ g₂⟩
  intro hzero
  let w0 : PolynomialDolbeaultSpace n := (0, 0, 0, 0, fun _ _ ↦ 1)
  have hw0 := congr_fun (congr_fun
    (congr_arg (fun z : PolynomialDolbeaultSpace n ↦ z.2.2.2.2) (LinearMap.congr_fun hzero w0)) i0)
    i0
  change (g₁ ((ddbar (polynomialEndAlgebra n).toDeligneDolbeaultComplex g₂) w0)).2.2.2.2 i0 i0 =
    0 at hw0
  simp only [ddbar_apply, polynomialEndAlgebra, endDolbeaultAlgebra, endDHol, endDBar, endParity,
    polynomialGradedComplex, polynomialDolbeaultComplex, g₁, g₂, w0, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hw0
  norm_num at hw0

/-- First operator $\partial$ of the $\mathbb{R}^3$ sharpness counterexample:
$\partial(x_0, x_1, x_2) = (0, x_0 + x_2, 0)$. -/
def nonAnticommutingDHol : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi fun i ↦
    if i = 1 then
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    else 0

/-- Second operator $\bar\partial$ of the $\mathbb{R}^3$ sharpness counterexample:
$\bar\partial(x_0, x_1, x_2) = (0, 0, x_1)$. -/
def nonAnticommutingDBar : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi fun i ↦ if i = 2 then LinearMap.proj 1 else 0

/-- Sharpness of anticommutativity $\partial \circ \bar\partial + \bar\partial \circ \partial = 0$:
on $\mathbb{R}^3$, the square-zero `ℝ`-linear pair `(nonAnticommutingDHol, nonAnticommutingDBar)`
satisfies $\partial^2 = 0$ and $\bar\partial^2 = 0$, violates
$\partial \circ \bar\partial + \bar\partial \circ \partial = 0$, has
$(\partial + \bar\partial)^2 \neq 0$ and $(\partial \circ \bar\partial)^2 \neq 0$, and fails to
annihilate $\mathrm{im}\,\partial + \mathrm{im}\,\bar\partial$. -/
theorem nonAnticommuting_sharpness :
    nonAnticommutingDHol.comp nonAnticommutingDHol = 0 ∧
      nonAnticommutingDBar.comp nonAnticommutingDBar = 0 ∧
        nonAnticommutingDHol.comp nonAnticommutingDBar +
            nonAnticommutingDBar.comp nonAnticommutingDHol ≠ 0 ∧
          (nonAnticommutingDHol + nonAnticommutingDBar).comp
              (nonAnticommutingDHol + nonAnticommutingDBar) ≠ 0 ∧
            (nonAnticommutingDHol.comp nonAnticommutingDBar).comp
                (nonAnticommutingDHol.comp nonAnticommutingDBar) ≠ 0 ∧
              ∃ w ∈ LinearMap.range nonAnticommutingDHol + LinearMap.range nonAnticommutingDBar,
                (nonAnticommutingDHol.comp nonAnticommutingDBar) w ≠ 0 := by
  let e0 : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 3 → ℝ := nonAnticommutingDHol e0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | n, hn⟩
    · rfl
    · exact add_zero 0
    · rfl
    · omega
  · refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · omega
  · intro hanti
    have h2 := congr_fun (LinearMap.congr_fun hanti e0) 2
    change (0 : ℝ) + (1 + 0) = 0 at h2
    norm_num at h2
  · intro hd2
    have h2 := congr_fun (LinearMap.congr_fun hd2 e0) 2
    change (0 : ℝ) + ((1 + 0) + 0) = 0 at h2
    norm_num at h2
  · intro hddbar2
    have h1 := congr_fun (LinearMap.congr_fun hddbar2 e1) 1
    change (0 : ℝ) + (0 + (1 + 0)) = 0 at h1
    norm_num at h1
  · refine ⟨e1, Submodule.mem_sup_left ⟨e0, rfl⟩, ?_⟩
    intro hw
    have h1 := congr_fun hw 1
    change (0 : ℝ) + (1 + 0) = 0 at h1
    norm_num at h1

/-- Two-dimensional graded Koszul complex on $\mathbb{R}^2$ with $\partial(x_0, x_1) = (x_1, 0)$,
$\bar\partial = 0$, and parity $J(x_0, x_1) = (x_0, -x_1)$. -/
def koszulGradedComplex : GradedDolbeaultComplex (Fin 2 → ℝ) where
  dHol := LinearMap.pi fun i ↦ if i = 0 then LinearMap.proj 1 else 0
  dBar := 0
  dHol_comp_dHol := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · omega
  dBar_comp_dBar := rfl
  dHol_comp_dBar_add_dBar_comp_dHol := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | n, hn⟩
    · exact add_zero 0
    · exact add_zero 0
    · omega
  grading := LinearMap.pi fun i ↦ if i = 0 then LinearMap.proj 0 else -LinearMap.proj 1
  grading_comp_grading := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | n, hn⟩
    · rfl
    · exact neg_neg (x 1)
    · omega
  dHol_comp_grading := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | n, hn⟩
    · rfl
    · exact (neg_neg 0).symm
    · omega
  dBar_comp_grading := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with ⟨_ | _ | n, hn⟩
    · exact neg_zero.symm
    · exact (neg_neg 0).symm
    · omega

/-- Four-dimensional graded endomorphism `DeligneDolbeaultAlgebra` on `Fin 2 → ℝ`. -/
def koszulEndAlgebra : DeligneDolbeaultAlgebra (Module.End ℝ (Fin 2 → ℝ)) :=
  endDolbeaultAlgebra koszulGradedComplex

/-- Sharpness of biclosedness in `mul_mem_dolbeaultCoboundary_of_biclosed_right`: in
`koszulEndAlgebra`, there exists a coboundary $H \in \mathrm{im}\,\partial +
\mathrm{im}\,\bar\partial$ and an even $\bar\partial$-closed operator $\Omega$ with
$\partial \Omega \neq 0$ such that $H \cdot \Omega \notin \mathrm{im}\,\partial +
\mathrm{im}\,\bar\partial$. -/
theorem koszul_biclosed_sharpness :
    ∃ H ∈ dolbeaultCoboundary koszulEndAlgebra.toDeligneDolbeaultComplex,
      ∃ Ω : Module.End ℝ (Fin 2 → ℝ),
        koszulEndAlgebra.parity Ω = Ω ∧
          koszulEndAlgebra.dBar Ω = 0 ∧
            koszulEndAlgebra.dHol Ω ≠ 0 ∧
              H * Ω ∉ dolbeaultCoboundary koszulEndAlgebra.toDeligneDolbeaultComplex := by
  let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let U : Module.End ℝ (Fin 2 → ℝ) :=
    LinearMap.pi fun i ↦ if i = 1 then LinearMap.proj 0 else 0
  let H : Module.End ℝ (Fin 2 → ℝ) := koszulEndAlgebra.dHol U
  let Ω : Module.End ℝ (Fin 2 → ℝ) :=
    LinearMap.pi fun i ↦ if i = 0 then LinearMap.proj 0 else 0
  have fin2_ext {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
    funext ⟨i, hi⟩
    rcases i with _ | _ | n
    · exact h0
    · exact h1
    · omega
  have hΩ_even : koszulEndAlgebra.parity Ω = Ω :=
    LinearMap.ext fun x ↦ fin2_ext rfl neg_zero
  have hd0 : koszulGradedComplex.dHol e0 = 0 := fin2_ext rfl rfl
  have hd1 : koszulGradedComplex.grading (koszulGradedComplex.dHol e1) = e0 :=
    fin2_ext rfl neg_zero
  have hΩ0 : Ω e0 = e0 := fin2_ext rfl rfl
  have hΩ1 : Ω e1 = 0 := fin2_ext rfl rfl
  have hU0 : U e0 = e1 := fin2_ext rfl rfl
  have hB0 : ∀ S : Module.End ℝ (Fin 2 → ℝ), koszulEndAlgebra.dBar S = 0 := fun S ↦ by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    simp only [koszulEndAlgebra, endDolbeaultAlgebra, endDBar, koszulGradedComplex,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, Pi.zero_apply, map_zero, sub_self]
  refine ⟨H, Submodule.mem_sup_left ⟨U, rfl⟩, Ω, hΩ_even, hB0 Ω, ?_, ?_⟩
  · intro hHol0
    have hv := congr_fun (LinearMap.congr_fun hHol0 e1) 0
    change (koszulGradedComplex.dHol (Ω e1) -
      koszulGradedComplex.grading (Ω (koszulGradedComplex.grading
        (koszulGradedComplex.dHol e1)))) 0 = 0 at hv
    rw [hΩ1, hd1, hΩ0, map_zero] at hv
    change (0 : ℝ) - 1 = 0 at hv
    norm_num at hv
  · intro hmem
    rw [dolbeaultCoboundary, Submodule.add_eq_sup, Submodule.mem_sup] at hmem
    rcases hmem with ⟨y₁, ⟨S₁, rfl⟩, y₂, ⟨S₂, rfl⟩, hAB⟩
    rw [hB0 S₂, add_zero] at hAB
    have h00 := congr_fun (LinearMap.congr_fun hAB e0) 0
    have h11 := congr_fun (LinearMap.congr_fun hAB e1) 1
    change (koszulGradedComplex.dHol (S₁ e0) -
      koszulGradedComplex.grading (S₁ (koszulGradedComplex.grading
        (koszulGradedComplex.dHol e0)))) 0 =
      (koszulGradedComplex.dHol (U (Ω e0)) -
        koszulGradedComplex.grading (U (koszulGradedComplex.grading
           (koszulGradedComplex.dHol (Ω e0))))) 0 at h00
    change (koszulGradedComplex.dHol (S₁ e1) -
      koszulGradedComplex.grading (S₁ (koszulGradedComplex.grading
        (koszulGradedComplex.dHol e1)))) 1 = H (Ω e1) 1 at h11
    rw [hΩ0, hd0, hU0, map_zero, map_zero, map_zero, sub_zero, map_zero, map_zero, sub_zero] at h00
    rw [hd1, hΩ1, map_zero] at h11
    change S₁ e0 1 = 1 at h00
    change (0 : ℝ) - -S₁ e0 1 = 0 at h11
    linarith

end AlgebraicGeometry.Arakelov.BurgosGreen.BurgosDolbeaultComplex

end
