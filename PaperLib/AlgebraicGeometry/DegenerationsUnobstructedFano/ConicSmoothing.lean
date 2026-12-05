module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.Localization
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.ProjIso
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import PaperLib.RingTheory.LocalRing.Node.MonomialBasis
public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Basic
public import TauCeti.RingTheory.MvPolynomial.Initial.Degeneration

import TauCeti.Algebra.Polynomial.Laurent.Smooth
import TauCeti.RingTheory.Node.Cotangent.Basic
import TauCeti.RingTheory.Node.Dimension

/-!
# Toric Binomial Degeneration and Unobstructed Smoothing of the Plane Fano Conic

Formalizes under standard Lean axioms the plane conic toric degeneration
$Q_{\mathrm{conic}} = X_0 X_1 - t X_2^2$, its $(1, 0, 0)$ weight-initial Rees realization, the
isomorphism $C_u \cong \mathbb{P}^1_R$ over $\mathrm{Spec}(R)$ for $u \in R^\times$ (yielding
smooth index-$2$ Fano polarization over fields), the reducible nodal special fiber at $t = 0$ with
$2$-dimensional Zariski cotangent space, affine chart flatness, punctured Laurent smoothness, and
rank-$1$ Tjurina module of the node.

## Main declarations
* `MvPolynomial.conicDegenerationForm`, `MvPolynomial.conicFiberForm`,
  `MvPolynomial.polyEquivMvPoly`, `AlgebraicGeometry.projectivePlaneConic`,
  `AlgebraicGeometry.projectivePlaneConicChartEquiv`: $Q_{\mathrm{conic}}$, $Q_a$, $C_a$, and
  $D_+(X_2)$ chart identification with $\mathrm{NodeAlgebra}$.
* `MvPolynomial.conicToricWeight`, `Ideal.weightReesIdeal_span_singleton`,
  `Ideal.weightReesIdeal_span_conicFiberForm_one`,
  `Ideal.weightInitialIdeal_span_conicFiberForm_one`: $(1, 0, 0)$ weight-Rees realization.
* `AlgebraicGeometry.Proj.isoOfGradedAlgEquiv`,
  `AlgebraicGeometry.conicQuotientVeroneseAlgEquiv`,
  `AlgebraicGeometry.conicIsoProjectiveLine`: Veronese isomorphism $C_u \cong \mathbb{P}^1_R$.
* `NodeAlgebra.residueFieldLocalizationJacobianZeroAlgEquiv`,
  `NodeAlgebra.finrank_cotangentSpace_localization_jacobianIdeal_zero`,
  `NodeAlgebra.not_isRegularLocalRing_localization_jacobianIdeal_zero`: nodal singularity.
* `NodeAlgebra.totalSpaceAlgEquiv`, `NodeAlgebra.puncturedFamilyLaurentEquiv`,
  `MvPolynomial.tjurinaNodeAlgEquiv`, `MvPolynomial.finrank_tjurinaNode`: smoothing & Tjurina rank.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped Polynomial LaurentPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
/-! ### 1. The Projective Plane Conic Degeneration Family and Affine Nodal Chart -/
namespace MvPolynomial
section ConicForms
variable (R : Type*) [CommRing R]
/-- The plane conic degeneration form $Q_{\mathrm{conic}} := X_0 X_1 - t X_2^2$. -/
def conicDegenerationForm : MvPolynomial (Fin 3) R[X] := X 0 * X 1 - C Polynomial.X * X 2 ^ 2

/-- Definitional unfolding of `conicDegenerationForm`. -/
theorem conicDegenerationForm_def :
    conicDegenerationForm R = X 0 * X 1 - C Polynomial.X * X 2 ^ 2 := rfl

/-- The conic degeneration polynomial $Q_{\mathrm{conic}}$ is homogeneous of total degree $2$. -/
theorem isHomogeneous_conicDegenerationForm : (conicDegenerationForm R).IsHomogeneous 2 :=
  ((isHomogeneous_X R[X] (0 : Fin 3)).mul (isHomogeneous_X R[X] 1)).sub (by
    simpa using (isHomogeneous_C (Fin 3) (Polynomial.X : R[X])).mul ((isHomogeneous_X _ 2).pow 2))

/-- Specialized homogeneous quadratic fiber form $Q_a := X_0 X_1 - a X_2^2 \in R[X_0, X_1, X_2]$. -/
def conicFiberForm (a : R) : MvPolynomial (Fin 3) R := X 0 * X 1 - C a * X 2 ^ 2

/-- Definitional unfolding of `conicFiberForm`. -/
theorem conicFiberForm_def (a : R) : conicFiberForm R a = X 0 * X 1 - C a * X 2 ^ 2 := rfl

/-- At every parameter $a \in R$, the fiber form $Q_a$ is homogeneous of total degree $2$. -/
theorem isHomogeneous_conicFiberForm (a : R) : (conicFiberForm R a).IsHomogeneous 2 :=
  ((isHomogeneous_X R (0 : Fin 3)).mul (isHomogeneous_X R 1)).sub
    (by simpa using (isHomogeneous_C (Fin 3) a).mul ((isHomogeneous_X R 2).pow 2))

/-- At $a = 0$, the conic fiber form specializes to the reducible quadratic $X_0 X_1$. -/
@[simp, grind =] theorem conicFiberForm_zero : conicFiberForm R 0 = X 0 * X 1 := by
  simp [conicFiberForm_def]

/-- At $a = 1$, the conic fiber form specializes to $X_0 X_1 - X_2^2$. -/
@[simp, grind =] theorem conicFiberForm_one : conicFiberForm R 1 = X 0 * X 1 - X 2 ^ 2 := by
  simp [conicFiberForm_def]

/-- Evaluating the parameter $t \mapsto a$ specializes $Q_{\mathrm{conic}}$ to $Q_a$. -/
@[simp, grind =] theorem map_evalRingHom_conicDegenerationForm (a : R) :
    MvPolynomial.map (Polynomial.evalRingHom a) (conicDegenerationForm R) = conicFiberForm R a := by
  simp [conicDegenerationForm_def, conicFiberForm_def]

/-- Evaluating $t \mapsto 0$ via `constantCoeff` specializes $Q_{\mathrm{conic}}$ to $X_0 X_1$. -/
@[simp, grind =] theorem map_constantCoeff_conicDegenerationForm :
    MvPolynomial.map Polynomial.constantCoeff (conicDegenerationForm R) = X 0 * X 1 := by
  simp [conicDegenerationForm_def]

/-- Dehomogenizing $Q_a$ on the affine chart $X_2 = 1$ gives $X_0 X_1 - a \in R[X_0, X_1]$. -/
@[simp, grind =] theorem dehomogenize_two_conicFiberForm (a : R) :
    TauCeti.dehomogenize 2 (conicFiberForm R a) = X 0 * X 1 - C a := by
  simp [conicFiberForm_def]; rfl

/-- Dehomogenizing $Q_{\mathrm{conic}}$ on $X_2 = 1$ gives $X_0 X_1 - t \in (R[t])[X_0, X_1]$. -/
@[simp, grind =] theorem dehomogenize_two_conicDegenerationForm :
    TauCeti.dehomogenize 2 (conicDegenerationForm R) = X 0 * X 1 - C Polynomial.X := by
  simp [conicDegenerationForm_def]; rfl
end ConicForms
section PolyEquivMvPoly
variable (R : Type*) [CommSemiring R] (σ : Type*)
/-- Canonical $R$-algebra isomorphism $(R[X_i])_{i \in \sigma}[t] \simeq_R (R[t])[X_i]$. -/
def polyEquivMvPoly : (MvPolynomial σ R)[X] ≃ₐ[R] MvPolynomial σ R[X] :=
  (optionEquivLeft R σ).symm.trans (optionEquivRight R σ)

/-- Definitional unfolding of `polyEquivMvPoly`. -/
theorem polyEquivMvPoly_def :
    polyEquivMvPoly R σ = (optionEquivLeft R σ).symm.trans (optionEquivRight R σ) := by rfl

/-- `polyEquivMvPoly` sends the polynomial indeterminate $t$ to the constant $C(t)$. -/
@[simp, grind =] theorem polyEquivMvPoly_X : polyEquivMvPoly R σ Polynomial.X = C Polynomial.X := by
  simp [polyEquivMvPoly_def]

/-- `polyEquivMvPoly` sends a constant multivariate variable $C(X_i)$ to $X_i$. -/
@[simp, grind =] theorem polyEquivMvPoly_C_X (i : σ) :
    polyEquivMvPoly R σ (Polynomial.C (X i)) = X i := by
  simp [polyEquivMvPoly_def, show (optionEquivLeft R σ).symm (Polynomial.C (X i)) = X (some i) from
    (optionEquivLeft R σ).injective (by simp)]

/-- `polyEquivMvPoly` sends a nested scalar constant $C(C(r))$ to $C(C(r))$. -/
@[simp, grind =] theorem polyEquivMvPoly_C_C (r : R) :
    polyEquivMvPoly R σ (Polynomial.C (C r)) = C (Polynomial.C r) := by simp [polyEquivMvPoly_def]

/-- The inverse of `polyEquivMvPoly` sends $X_i$ to the constant polynomial $C(X_i)$. -/
@[simp, grind =] theorem polyEquivMvPoly_symm_X (i : σ) :
    (polyEquivMvPoly R σ).symm (X i) = Polynomial.C (X i) :=
  (polyEquivMvPoly R σ).injective (by simp)

/-- The inverse of `polyEquivMvPoly` sends the constant $C(t)$ to the indeterminate $t$. -/
@[simp, grind =] theorem polyEquivMvPoly_symm_C_X :
    (polyEquivMvPoly R σ).symm (C Polynomial.X) = Polynomial.X :=
  (polyEquivMvPoly R σ).injective (by simp)
end PolyEquivMvPoly
end MvPolynomial
namespace NodeAlgebra
open TauCeti (NodeAlgebra)
open TauCeti.NodeAlgebra
/-- Canonical $R$-algebra isomorphism $R[X_0, X_1] / (X_0 X_1 - a) \simeq_R R[x, y] / (x y - a)$. -/
def mvPolynomialQuotientEquiv (R : Type*) [CommRing R] (a : R) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a})
      ≃ₐ[R] NodeAlgebra R a :=
  (Ideal.quotientEquivAlgOfEq R (show _ = RingHom.ker (mk a) from (ker_mk a).symm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (mk_surjective a))

/-- Definitional unfolding of `mvPolynomialQuotientEquiv`. -/
theorem mvPolynomialQuotientEquiv_def (R : Type*) [CommRing R] (a : R) :
    mvPolynomialQuotientEquiv R a =
      (Ideal.quotientEquivAlgOfEq R (show _ = RingHom.ker (mk a) from (ker_mk a).symm)).trans
        (Ideal.quotientKerAlgEquivOfSurjective (mk_surjective a)) := by rfl

/-- `mvPolynomialQuotientEquiv` sends the quotient class of $p$ to `TauCeti.NodeAlgebra.mk a p`. -/
@[simp, grind =] theorem mvPolynomialQuotientEquiv_mk {R : Type*} [CommRing R] (a : R)
    (p : MvPolynomial (Fin 2) R) :
    mvPolynomialQuotientEquiv R a (Ideal.Quotient.mk _ p) = mk a p := by
  rw [mvPolynomialQuotientEquiv_def, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]; rfl

/-- The inverse of `mvPolynomialQuotientEquiv` sends `coord a i` to the class of $X_i$. -/
@[simp, grind =] theorem mvPolynomialQuotientEquiv_symm_coord {R : Type*} [CommRing R] (a : R)
    (i : Fin 2) : (mvPolynomialQuotientEquiv R a).symm (coord a i) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := (mvPolynomialQuotientEquiv R a).injective (by simp)
end NodeAlgebra
namespace AlgebraicGeometry
open TauCeti.AlgebraicGeometry (projectivePlaneCurve projectiveLine)
open TauCeti.AlgebraicGeometry.projectivePlaneCurve (ideal map_dehomogenize_ideal
  chartSectionsEquiv chartSectionsEquiv_awayToSection chartSectionsEquiv_appLE)
section ConicChart
variable (R : Type u) [CommRing R] (a : R)
/-- The projective plane conic $C_a := \mathrm{Proj}(R[X_0, X_1, X_2] / (X_0 X_1 - a X_2^2))$. -/
abbrev projectivePlaneConic : Scheme.{u} :=
  projectivePlaneCurve (MvPolynomial.isHomogeneous_conicFiberForm R a)

/-- Definitional unfolding of `projectivePlaneConic`. -/
theorem projectivePlaneConic_def : projectivePlaneConic R a =
    projectivePlaneCurve (MvPolynomial.isHomogeneous_conicFiberForm R a) := by rfl

/-- Homogeneous localization of $C_a$ away from $X_2$ is isomorphic to $R[x, y] / (x y - a)$. -/
def projectivePlaneConicAwayNodeEquiv : Away (ideal
    (MvPolynomial.isHomogeneous_conicFiberForm R a)).quotientGrading
    (Ideal.Quotient.mk _ (MvPolynomial.X 2)) ≃ₐ[R] TauCeti.NodeAlgebra R a :=
  (((ideal (MvPolynomial.isHomogeneous_conicFiberForm R a)
      ).awayEquivDehomogenize 2).trans (Ideal.quotientEquivAlgOfEq R
      ((map_dehomogenize_ideal _ 2).trans
        (by rw [MvPolynomial.dehomogenize_two_conicFiberForm])))).trans
    (NodeAlgebra.mvPolynomialQuotientEquiv R a)

/-- Definitional unfolding of `projectivePlaneConicAwayNodeEquiv`. -/
theorem projectivePlaneConicAwayNodeEquiv_def : projectivePlaneConicAwayNodeEquiv R a =
    (((ideal (MvPolynomial.isHomogeneous_conicFiberForm R a)
      ).awayEquivDehomogenize 2).trans (Ideal.quotientEquivAlgOfEq R
      ((map_dehomogenize_ideal _ 2).trans
        (by rw [MvPolynomial.dehomogenize_two_conicFiberForm])))).trans
      (NodeAlgebra.mvPolynomialQuotientEquiv R a) := rfl

/-- On a homogeneous fraction $p / X_2^m$, `projectivePlaneConicAwayNodeEquiv` dehomogenizes. -/
@[simp, grind =] theorem projectivePlaneConicAwayNodeEquiv_mk {m : ℕ} {p : MvPolynomial (Fin 3) R}
    (hp : Ideal.Quotient.mk (ideal
      (MvPolynomial.isHomogeneous_conicFiberForm R a)).toIdeal p ∈ (ideal
      (MvPolynomial.isHomogeneous_conicFiberForm R a)).quotientGrading (m • 1)) :
    projectivePlaneConicAwayNodeEquiv R a (Away.mk _ ((ideal
      (MvPolynomial.isHomogeneous_conicFiberForm R a)).mk_X_mem_quotientGrading 2) m _ hp) =
      TauCeti.NodeAlgebra.mk a (TauCeti.dehomogenize 2 p) := by
  simp [projectivePlaneConicAwayNodeEquiv_def]

/-- Sections on $D_+(X_2) \subseteq C_a$ are isomorphic to $\mathrm{NodeAlgebra}(R, a)$. -/
def projectivePlaneConicChartEquiv : Γ(projectivePlaneConic R a, Proj.basicOpen
    (ideal (MvPolynomial.isHomogeneous_conicFiberForm R a)).quotientGrading
    (Ideal.Quotient.mk _ (MvPolynomial.X 2))) ≃+* TauCeti.NodeAlgebra R a :=
  (chartSectionsEquiv (MvPolynomial.isHomogeneous_conicFiberForm R a) 2).trans
    ((Ideal.quotientEquivAlgOfEq R (by rw [MvPolynomial.dehomogenize_two_conicFiberForm])).trans
      (NodeAlgebra.mvPolynomialQuotientEquiv R a)).toRingEquiv

/-- Definitional unfolding of `projectivePlaneConicChartEquiv`. -/
theorem projectivePlaneConicChartEquiv_def : projectivePlaneConicChartEquiv R a =
    (chartSectionsEquiv (MvPolynomial.isHomogeneous_conicFiberForm R a) 2
      ).trans ((Ideal.quotientEquivAlgOfEq R (by rw [MvPolynomial.dehomogenize_two_conicFiberForm])
      ).trans (NodeAlgebra.mvPolynomialQuotientEquiv R a)).toRingEquiv := rfl

/-- `projectivePlaneConicChartEquiv` agrees with `projectivePlaneConicAwayNodeEquiv` on `Away`. -/
@[simp, grind =] theorem projectivePlaneConicChartEquiv_awayToSection (x : Away
    (ideal (MvPolynomial.isHomogeneous_conicFiberForm R a)).quotientGrading
    (Ideal.Quotient.mk _ (MvPolynomial.X 2))) :
    projectivePlaneConicChartEquiv R a (Proj.awayToSection _ _ x) =
      projectivePlaneConicAwayNodeEquiv R a x := by
  simp only [projectivePlaneConicChartEquiv, projectivePlaneConicAwayNodeEquiv,
    RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply]
  rw [chartSectionsEquiv_awayToSection _ 2 x]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    ((ideal _).awayEquivDehomogenize 2 x)
  rw [← hr, Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientEquivAlgOfEq_mk]

/-- `projectivePlaneConicChartEquiv` carries base sections from $\mathrm{Spec}(R)$ to scalars. -/
@[simp, grind =] theorem projectivePlaneConicChartEquiv_appLE (s : Γ(Spec (.of R), ⊤)) :
    projectivePlaneConicChartEquiv R a
      ((projectivePlaneConic R a ↘ Spec (.of R)).appLE ⊤ _ le_top s) =
      algebraMap R (TauCeti.NodeAlgebra R a) ((Scheme.ΓSpecIso (.of R)).hom s) := by
  simp only [projectivePlaneConicChartEquiv, RingEquiv.trans_apply,
    chartSectionsEquiv_appLE]
  exact (((Ideal.quotientEquivAlgOfEq R _).trans
    (NodeAlgebra.mvPolynomialQuotientEquiv R a)).commutes _)
end ConicChart
end AlgebraicGeometry
/-! ### 2. Weight-Initial Rees Realization of the Conic Toric Degeneration -/
namespace MvPolynomial
/-- The toric weight vector $w = (1, 0, 0) : \mathrm{Fin}\, 3 \to \mathbb{N}$. -/
def conicToricWeight : Fin 3 → ℕ := ![1, 0, 0]

/-- Definitional unfolding of `conicToricWeight`. -/
theorem conicToricWeight_def : conicToricWeight = ![1, 0, 0] := by rfl

/-- The $0$-th coordinate of `conicToricWeight` is $1$. -/
@[simp, grind =] theorem conicToricWeight_zero : conicToricWeight 0 = 1 := by rfl

/-- The $1$-st coordinate of `conicToricWeight` is $0$. -/
@[simp, grind =] theorem conicToricWeight_one : conicToricWeight 1 = 0 := by rfl

/-- The $2$-nd coordinate of `conicToricWeight` is $0$. -/
@[simp, grind =] theorem conicToricWeight_two : conicToricWeight 2 = 0 := by rfl
section WeightProperties
variable (R : Type*) [CommRing R]
/-- The term $X_0 X_1 \in R[X_0, X_1, X_2]$ is $(1, 0, 0)$-weighted homogeneous of weight $1$. -/
theorem isWeightedHomogeneous_conicToricWeight_X_zero_mul_X_one :
    (X 0 * X 1 : MvPolynomial (Fin 3) R).IsWeightedHomogeneous conicToricWeight 1 := by
  simpa using (isWeightedHomogeneous_X R conicToricWeight 0).mul (isWeightedHomogeneous_X R _ 1)

/-- The monomial $X_2^2 \in R[X_0, X_1, X_2]$ is $(1, 0, 0)$-weighted homogeneous of weight $0$. -/
theorem isWeightedHomogeneous_conicToricWeight_X_two_sq :
    (X 2 ^ 2 : MvPolynomial (Fin 3) R).IsWeightedHomogeneous conicToricWeight 0 := by
  simpa using (isWeightedHomogeneous_X R conicToricWeight 2).pow 2

/-- Under $w = (1, 0, 0)$, $p = X_0 X_1 - X_2^2$ lies in step $1$ of the weight filtration. -/
theorem conicFiberForm_one_mem_weightFiltration :
    conicFiberForm R 1 ∈ TauCeti.MvPolynomial.weightFiltration R conicToricWeight 1 := by
  rw [conicFiberForm_one,
    ← TauCeti.MvPolynomial.weightFiltrationLT_sup_weightedHomogeneousSubmodule]
  refine sub_mem (Submodule.mem_sup_right ((mem_weightedHomogeneousSubmodule R conicToricWeight 1
    _).mpr (isWeightedHomogeneous_conicToricWeight_X_zero_mul_X_one R))) (Submodule.mem_sup_left ?_)
  rw [TauCeti.MvPolynomial.mem_weightFiltrationLT_iff]; intro u hu
  rw [isWeightedHomogeneous_conicToricWeight_X_two_sq R (mem_support_iff.mp hu)]; exact zero_lt_one

/-- The $(1, 0, 0)$-weight-$1$ homogeneous component of $X_0 X_1 - X_2^2$ is $X_0 X_1$. -/
theorem weightedHomogeneousComponent_one_conicFiberForm_one :
    weightedHomogeneousComponent conicToricWeight 1 (conicFiberForm R 1) = X 0 * X 1 := by
  rw [conicFiberForm_one, map_sub, weightedHomogeneousComponent_eq_self
    (isWeightedHomogeneous_conicToricWeight_X_zero_mul_X_one R),
    weightedHomogeneousComponent_eq_zero' (w := conicToricWeight) (n := 1) (φ := X 2 ^ 2) fun d hd ↦
      by rw [isWeightedHomogeneous_conicToricWeight_X_two_sq R (mem_support_iff.mp hd)]; decide,
    sub_zero]

/-- Over nontrivial $R$, $p = X_0 X_1 - X_2^2$ has exact $(1, 0, 0)$-weighted total degree $1$. -/
theorem weightedTotalDegree_conicFiberForm_one [Nontrivial R] :
    (conicFiberForm R 1).weightedTotalDegree conicToricWeight = 1 := by
  refine le_antisymm (TauCeti.MvPolynomial.mem_weightFiltration_iff_weightedTotalDegree_le.mp
    (conicFiberForm_one_mem_weightFiltration R)) ?_
  by_contra! hlt; have h0 := (weightedHomogeneousComponent_one_conicFiberForm_one R).symm.trans
    (weightedHomogeneousComponent_eq_zero _ _ hlt)
  have hev := congrArg (eval fun _ ↦ (1 : R)) h0; simp at hev

/-- The $(1, 0, 0)$-weight initial form of $X_0 X_1 - X_2^2 \in R[X_0, X_1, X_2]$ is $X_0 X_1$. -/
theorem weightInitialForm_conicFiberForm_one :
    weightInitialForm conicToricWeight (conicFiberForm R 1) = X 0 * X 1 := by
  nontriviality R; rw [weightInitialForm_def, weightedTotalDegree_conicFiberForm_one,
    weightedHomogeneousComponent_one_conicFiberForm_one]

/-- The degree-$1$ weight homogenization of $X_0 X_1 - X_2^2$ is $X_0 X_1 - X_2^2 t$. -/
theorem weightHomogenization_conicFiberForm_one :
    weightHomogenization R conicToricWeight 1 (conicFiberForm R 1) =
      Polynomial.C (X 0 * X 1) - Polynomial.C (X 2 ^ 2) * Polynomial.X := by
  have h01 : (X 0 * X 1 : MvPolynomial (Fin 3) R) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [← pow_one (X 0), ← pow_one (X 1), X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
  rw [conicFiberForm_one, map_sub, h01, X_pow_eq_monomial, weightHomogenization_monomial,
    weightHomogenization_monomial,
    show Finsupp.weight conicToricWeight (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) = 1
      by rw [map_add]; simp [Finsupp.weight_apply],
    show Finsupp.weight conicToricWeight (Finsupp.single (2 : Fin 3) 2) = 0 by
      simp [Finsupp.weight_apply], Nat.sub_self, Nat.sub_zero, Polynomial.monomial_zero_left,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, ← h01, ← X_pow_eq_monomial]

/-- Under `polyEquivMvPoly`, degree-$1$ weight homogenization maps $Q_1$ to $Q_{\mathrm{conic}}$. -/
theorem polyEquivMvPoly_weightHomogenization_conicFiberForm_one :
    polyEquivMvPoly R (Fin 3) (weightHomogenization R conicToricWeight 1 (conicFiberForm R 1)) =
      conicDegenerationForm R := by
  rw [weightHomogenization_conicFiberForm_one, conicDegenerationForm_def]
  simp [map_sub, map_mul, map_pow, mul_comm (C Polynomial.X)]
end WeightProperties
end MvPolynomial
namespace Ideal
section ConicWeightRees
open MvPolynomial TauCeti.MvPolynomial
private lemma weightedTotalDegree_mul_of_ne_zero {σ R : Type*} [CommRing R] [IsDomain R]
    (w : σ → ℕ) {p q : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).weightedTotalDegree w = p.weightedTotalDegree w + q.weightedTotalDegree w := by
  have hi := mul_ne_zero ((weightInitialForm_eq_zero_iff w p).not.mpr hp)
    ((weightInitialForm_eq_zero_iff w q).not.mpr hq)
  rw [← weightedTotalDegree_weightInitialForm w (p * q), weightInitialForm_mul]
  exact WithBot.coe_injective ((weightedTotalDegree_coe w _ hi).symm.trans
    (((isWeightedHomogeneous_weightInitialForm w p).mul
      (isWeightedHomogeneous_weightInitialForm w q)).weighted_total_degree hi))

/-- Over a domain $R$, the Rees ideal of $(p)$ is generated by top weight homogenization of $p$. -/
theorem weightReesIdeal_span_singleton {σ R : Type*} [CommRing R] [IsDomain R] (w : σ → ℕ)
    (p : MvPolynomial σ R) : (Ideal.span {p}).weightReesIdeal w =
      Ideal.span {weightHomogenization R w (p.weightedTotalDegree w) p} := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [Ideal.span_singleton_zero, Ideal.weightReesIdeal_def, Ideal.map_bot,
      weightedTotalDegree_zero, map_zero]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (weightReesHom_injective R w)
  refine le_antisymm (fun f hf ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr
    (weightHomogenization_mem_weightReesIdeal (Ideal.subset_span rfl)
      (mem_weightFiltration_iff_weightedTotalDegree_le.mpr le_rfl)))
  rw [← f.sum_weightHomogenization_coeff_weightReesHom (w := w)]
  refine Ideal.sum_mem _ fun n hn ↦ ?_
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (mem_weightReesIdeal_iff.mp hf n)
  have hh0 : h ≠ 0 := fun h0 ↦ Polynomial.mem_support_iff.mp hn (by simp [hh, h0])
  have hfn := mem_weightFiltration_iff_weightedTotalDegree_le.mp
    (f.coeff_weightReesHom_mem_weightFiltration n (w := w))
  rw [hh, weightedTotalDegree_mul_of_ne_zero w hp hh0] at hfn
  rw [hh, show n = p.weightedTotalDegree w + (n - p.weightedTotalDegree w) by omega,
    weightHomogenization_mul (mem_weightFiltration_iff_weightedTotalDegree_le.mpr le_rfl)
      (mem_weightFiltration_iff_weightedTotalDegree_le.mpr (by omega))]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- Over an integral domain $R$, the $(1, 0, 0)$-Rees ideal of $Q_1$ is $(X_0 X_1 - X_2^2 t)$. -/
theorem weightReesIdeal_span_conicFiberForm_one (R : Type*) [CommRing R] [IsDomain R] :
    (Ideal.span {conicFiberForm R 1}).weightReesIdeal conicToricWeight =
      Ideal.span {Polynomial.C (X 0 * X 1) - Polynomial.C (X 2 ^ 2) * Polynomial.X} := by
  rw [weightReesIdeal_span_singleton, weightedTotalDegree_conicFiberForm_one,
    weightHomogenization_conicFiberForm_one]

/-- Over an integral domain $R$, the $(1, 0, 0)$-weight-initial ideal of $Q_1$ is $(X_0 X_1)$. -/
theorem weightInitialIdeal_span_conicFiberForm_one (R : Type*) [CommRing R] [IsDomain R] :
    (Ideal.span {conicFiberForm R 1}).weightInitialIdeal conicToricWeight =
      Ideal.span {X 0 * X 1} := by
  rw [weightInitialIdeal_span_singleton, weightInitialForm_conicFiberForm_one]
end ConicWeightRees
end Ideal
/-! ### 3. Smooth Rational Fano General Fiber vs. Reducible Nodal Special Fiber -/
namespace AlgebraicGeometry.Proj
section GradedProjHelper
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
/-- Scheme isomorphism `Proj 𝒜 ≅ Proj ℬ` induced by a degree-preserving $R$-algebra isomorphism. -/
def isoOfGradedAlgEquiv (e : A ≃ₐ[R] B)
    (he : ∀ n x, x ∈ 𝒜 n → e x ∈ ℬ n) : Proj 𝒜 ≅ Proj ℬ :=
  Proj.mapIso (GradedRingHom.mk (e.symm : B →+* A) fun {n y} hy ↦ by
      let f : 𝒜 →+*ᵍ ℬ := GradedRingHom.mk (e : A →+* B) @he
      suffices h : e.symm y = DirectSum.decompose 𝒜 (e.symm y) n from h ▸ SetLike.coe_mem _
      apply e.injective
      calc e (e.symm y) = y := e.apply_symm_apply y
        _ = DirectSum.decompose ℬ (f (e.symm y)) n := by
            change y = DirectSum.decompose ℬ (e (e.symm y)) n
            rw [e.apply_symm_apply, DirectSum.decompose_of_mem_same ℬ hy]
        _ = e (DirectSum.decompose 𝒜 (e.symm y) n) :=
            (f.map_directSumDecompose (x := e.symm y) (i := n)).symm)
    (GradedRingHom.mk (e : A →+* B) @he) e.symm_apply_apply e.apply_symm_apply

/-- Definitional unfolding of `AlgebraicGeometry.Proj.isoOfGradedAlgEquiv`. -/
theorem isoOfGradedAlgEquiv_def (e : A ≃ₐ[R] B)
    (he : ∀ n x, x ∈ 𝒜 n → e x ∈ ℬ n) : Proj.isoOfGradedAlgEquiv e he =
      Proj.mapIso (GradedRingHom.mk (e.symm : B →+* A) fun {n y} hy ↦ by
          let f : 𝒜 →+*ᵍ ℬ := GradedRingHom.mk (e : A →+* B) @he
          suffices h : e.symm y = DirectSum.decompose 𝒜 (e.symm y) n from h ▸ SetLike.coe_mem _
          apply e.injective
          calc e (e.symm y) = y := e.apply_symm_apply y
            _ = DirectSum.decompose ℬ (f (e.symm y)) n := by
                change y = DirectSum.decompose ℬ (e (e.symm y)) n
                rw [e.apply_symm_apply, DirectSum.decompose_of_mem_same ℬ hy]
            _ = e (DirectSum.decompose 𝒜 (e.symm y) n) :=
                (f.map_directSumDecompose (x := e.symm y) (i := n)).symm)
        (GradedRingHom.mk (e : A →+* B) @he) e.symm_apply_apply e.apply_symm_apply := rfl

private lemma isoOfGradedAlgEquiv_hom_toSpecCoeff (e : A ≃ₐ[R] B)
    (he : ∀ n x, x ∈ 𝒜 n → e x ∈ ℬ n) :
    (Proj.isoOfGradedAlgEquiv e he).hom ≫ Proj.toSpecCoeff ℬ = Proj.toSpecCoeff 𝒜 := by
  refine (congrArg (· ≫ Proj.toSpecCoeff ℬ) (Proj.mapIso_hom _ _ _ _)).trans
    (Proj.map_toSpecCoeff ℬ _ _ fun r ↦ Subtype.ext ?_)
  change e.symm (algebraMap R (ℬ 0) r : B) = (algebraMap R (𝒜 0) r : A)
  rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap, e.symm.commutes]

private lemma isoOfGradedAlgEquiv_inv_toSpecCoeff (e : A ≃ₐ[R] B)
    (he : ∀ n x, x ∈ 𝒜 n → e x ∈ ℬ n) :
    (Proj.isoOfGradedAlgEquiv e he).inv ≫ Proj.toSpecCoeff 𝒜 = Proj.toSpecCoeff ℬ := by
  rw [Iso.inv_comp_eq, ← isoOfGradedAlgEquiv_hom_toSpecCoeff e he]
end GradedProjHelper
end AlgebraicGeometry.Proj
namespace AlgebraicGeometry
open TauCeti.AlgebraicGeometry (projectivePlaneCurve projectiveLine)
open TauCeti.AlgebraicGeometry.projectivePlaneCurve (ideal toIdeal_ideal)
section SmoothGeneralConic
section ConicVeronese
open _root_.MvPolynomial (X C monomial aeval homogeneousSubmodule monomial_eq X_pow_eq_monomial
  C_eq_smul_one monomial_mul_monomial smul_monomial aeval_X aeval_C mem_homogeneousSubmodule
  isHomogeneous_monomial basisMonomials coe_basisMonomials homogeneousComponent
  coeff_homogeneousComponent)
variable {R : Type u} [CommRing R]
private def conicVeronesePolyHom (u : R) : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![C u * X 0 ^ 2, X 1 ^ 2, X 0 * X 1]

private lemma conicVeronesePolyHom_monomial (u : R) (e : Fin 3 →₀ ℕ) (r : R) :
    conicVeronesePolyHom u (monomial e r) = monomial
      (Finsupp.single 0 (2 * e 0 + e 2) + Finsupp.single 1 (2 * e 1 + e 2)) (r * u ^ e 0) := by
  rw [monomial_eq, map_mul, show conicVeronesePolyHom u (C r) = C r by simp [conicVeronesePolyHom],
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_three]
  simp only [conicVeronesePolyHom, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_pow, ← pow_mul]
  refine (show _ = C (r * u ^ e 0) * ((X 0 : MvPolynomial (Fin 2) R) ^ (2 * e 0 + e 2) *
    X 1 ^ (2 * e 1 + e 2)) by rw [map_mul, map_pow, pow_add, pow_add]; ring).trans ?_
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_eq_smul_one, monomial_mul_monomial, one_mul,
    smul_mul_assoc, one_mul, smul_monomial, smul_eq_mul, mul_one]

private lemma conicVeronesePolyHom_conicFiberForm (u : R) :
    conicVeronesePolyHom u (_root_.MvPolynomial.conicFiberForm R u) = 0 := by
  simp only [conicVeronesePolyHom, _root_.MvPolynomial.conicFiberForm_def, map_sub, map_mul,
    map_pow, aeval_X, aeval_C, _root_.MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma isHomogeneous_conicVeronesePolyHom_of_isHomogeneous (u : R) {n : ℕ}
    {p : MvPolynomial (Fin 3) R} (hp : p.IsHomogeneous n) :
    (conicVeronesePolyHom u p).IsHomogeneous (n * 2) := by
  rw [← mem_homogeneousSubmodule, p.as_sum, map_sum]; refine Submodule.sum_mem _ fun e he ↦ ?_
  rw [conicVeronesePolyHom_monomial, mem_homogeneousSubmodule]; refine isHomogeneous_monomial _ ?_
  have hen : e 0 + e 1 + e 2 = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using
      hp (_root_.MvPolynomial.mem_support_iff.mp he)
  rw [Finsupp.degree_eq_weight_one, map_add]
  simp only [Finsupp.weight_apply, smul_eq_mul, mul_one, Finsupp.sum_single_index]; omega

private lemma conicVeronesePolyHom_mem_veroneseSubalgebra (u : R) (p : MvPolynomial (Fin 3) R) :
    aeval ![C u * X 0 ^ 2, X 1 ^ 2, X 0 * X 1] p ∈
      veroneseSubalgebra (homogeneousSubmodule (Fin 2) R) 2 := by
  classical
  change conicVeronesePolyHom u p ∈ _
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin 3) R) p, map_sum]
  exact Subalgebra.sum_mem _ fun n _ ↦ mem_veroneseSubalgebra_of_mem_mul (k := n)
    ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_conicVeronesePolyHom_of_isHomogeneous u
      ((mem_homogeneousSubmodule n _).mp (SetLike.coe_mem _))))

private abbrev conicIdeal (u : R) : Ideal (MvPolynomial (Fin 3) R) :=
  (ideal (MvPolynomial.isHomogeneous_conicFiberForm R u)).toIdeal

private def conicQuotientToVeronese (u : R) : (MvPolynomial (Fin 3) R ⧸ conicIdeal u) →ₐ[R]
    veroneseSubalgebra (homogeneousSubmodule (Fin 2) R) 2 :=
  Ideal.Quotient.liftₐ _ ((aeval ![C u * X 0 ^ 2, X 1 ^ 2, X 0 * X 1]).codRestrict _
    (conicVeronesePolyHom_mem_veroneseSubalgebra u)) fun p hp ↦ Subtype.ext <| by
      rw [conicIdeal, toIdeal_ideal] at hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      change conicVeronesePolyHom u _ = 0; simp [conicVeronesePolyHom_conicFiberForm]

private def veroneseInvLinear (u : R) (hu : IsUnit u) :
    MvPolynomial (Fin 2) R →ₗ[R] (MvPolynomial (Fin 3) R ⧸ conicIdeal u) :=
  (basisMonomials (Fin 2) R).constr R fun d ↦ if Even (d 0 + d 1) then
    algebraMap R _ ((↑hu.unit⁻¹ : R) ^ (d 0 / 2)) * (Ideal.Quotient.mk (conicIdeal u) (X 0)) ^
      (d 0 / 2) * (Ideal.Quotient.mk _ (X 1)) ^ (d 1 / 2) * (Ideal.Quotient.mk _ (X 2)) ^ (d 0 % 2)
  else 0

private lemma veroneseInvLinear_monomial {u : R} (hu : IsUnit u) (d : Fin 2 →₀ ℕ) (r : R) :
    veroneseInvLinear u hu (monomial d r) = if Even (d 0 + d 1) then
      algebraMap R _ (r * (↑hu.unit⁻¹ : R) ^ (d 0 / 2)) * (Ideal.Quotient.mk _ (X 0)) ^ (d 0 / 2) *
        (Ideal.Quotient.mk _ (X 1)) ^ (d 1 / 2) * (Ideal.Quotient.mk _ (X 2)) ^ (d 0 % 2)
    else 0 := by
  have hsmul (z : MvPolynomial (Fin 3) R ⧸ conicIdeal u) : r • z = algebraMap R _ r * z := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z; change Ideal.Quotient.mk _ (r • q) = _
    rw [_root_.Algebra.smul_def, map_mul, ← Ideal.Quotient.mkₐ_eq_mk R,
      (Ideal.Quotient.mkₐ R _).commutes r, Ideal.Quotient.mkₐ_eq_mk]
  rw [show monomial d r = r • basisMonomials (Fin 2) R d by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one],
    map_smul, veroneseInvLinear, Module.Basis.constr_basis]
  split_ifs <;> [ (rw [hsmul, map_mul]; ring); exact smul_zero r ]

private lemma mk_X_two_sq_eq {u : R} (hu : IsUnit u) :
    (Ideal.Quotient.mk (conicIdeal u) (X 2)) ^ 2 =
      algebraMap R _ (↑hu.unit⁻¹ : R) * Ideal.Quotient.mk _ (X 0) * Ideal.Quotient.mk _ (X 1) := by
  set I := conicIdeal u
  have hrel : Ideal.Quotient.mk I (_root_.MvPolynomial.conicFiberForm R u) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      change _ ∈ (ideal _).toIdeal
      rw [toIdeal_ideal]; exact Ideal.subset_span rfl)
  rw [_root_.MvPolynomial.conicFiberForm_def, map_sub, map_mul, map_mul, map_pow,
    ← _root_.MvPolynomial.algebraMap_eq, ← Ideal.Quotient.mkₐ_eq_mk R,
    (Ideal.Quotient.mkₐ R I).commutes u, Ideal.Quotient.mkₐ_eq_mk, sub_eq_zero] at hrel
  calc _ = algebraMap R _ ((↑hu.unit⁻¹ : R) * u) * _ := by rw [hu.val_inv_mul, map_one, one_mul]
    _ = algebraMap R _ (↑hu.unit⁻¹ : R) * (algebraMap R _ u * _) := by rw [map_mul, mul_assoc]
    _ = _ := by rw [← hrel, mul_assoc]

private lemma bijective_conicQuotientToVeronese {u : R} (hu : IsUnit u) :
    Function.Bijective (conicQuotientToVeronese u) := by
  classical
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ veroneseInvLinear u hu y.1, ?_, ?_⟩
  · rintro z; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change veroneseInvLinear u hu (conicVeronesePolyHom u p) = Ideal.Quotient.mk (conicIdeal u) p
    induction p using _root_.MvPolynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | monomial e r =>
      let I := conicIdeal u
      let d : Fin 2 →₀ ℕ := Finsupp.single 0 (2 * e 0 + e 2) + Finsupp.single 1 (2 * e 1 + e 2)
      have hd : d 0 = 2 * e 0 + e 2 ∧ d 1 = 2 * e 1 + e 2 := by simp [d]
      rw [conicVeronesePolyHom_monomial, veroneseInvLinear_monomial hu d (r * u ^ e 0),
        ite_eq_left ⟨e 0 + e 1 + e 2, by omega⟩, show d 0 / 2 = e 0 + e 2 / 2 by omega,
        show d 1 / 2 = e 1 + e 2 / 2 by omega, show d 0 % 2 = e 2 % 2 by omega]
      have hx2 : (Ideal.Quotient.mk I (X 2)) ^ e 2 = algebraMap R _ ((↑hu.unit⁻¹ : R) ^ (e 2 / 2)) *
            (Ideal.Quotient.mk I (X 0)) ^ (e 2 / 2) * (Ideal.Quotient.mk I (X 1)) ^ (e 2 / 2) *
            (Ideal.Quotient.mk I (X 2)) ^ (e 2 % 2) := by
        conv_lhs => rw [← Nat.div_add_mod (e 2) 2, pow_add, pow_mul, mk_X_two_sq_eq hu]
        rw [mul_pow, mul_pow, ← map_pow]
      have hrhs : Ideal.Quotient.mk I (monomial e r) = algebraMap R _ r *
          (Ideal.Quotient.mk I (X 0)) ^ e 0 * (Ideal.Quotient.mk I (X 1)) ^ e 1 *
          (Ideal.Quotient.mk I (X 2)) ^ e 2 := by
        rw [monomial_eq, map_mul, ← _root_.MvPolynomial.algebraMap_eq, ← Ideal.Quotient.mkₐ_eq_mk R,
          (Ideal.Quotient.mkₐ R I).commutes r, Ideal.Quotient.mkₐ_eq_mk,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Fin.prod_univ_three]; simp [map_mul, map_pow, mul_assoc]
      have hcoef : r * u ^ e 0 * (↑hu.unit⁻¹ : R) ^ (e 0 + e 2 / 2) =
          r * (↑hu.unit⁻¹ : R) ^ (e 2 / 2) := by
        rw [pow_add, ← mul_assoc _ _ ((↑hu.unit⁻¹ : R) ^ (e 2 / 2)), mul_assoc r, ← mul_pow,
          hu.mul_val_inv, one_pow, mul_one]
      change algebraMap R (MvPolynomial (Fin 3) R ⧸ I) _ * _ * _ * _ = _
      rw [hrhs, hx2, hcoef, map_mul, pow_add, pow_add]; ring
  · intro y; apply Subtype.ext; dsimp only
    have hy_even : ∀ d ∈ (y : MvPolynomial (Fin 2) R).support, Even (d 0 + d 1) := by
      intro d hd; by_contra hodd
      have hcomp : homogeneousComponent (d 0 + d 1) (y : MvPolynomial (Fin 2) R) = 0 := by
        rw [← _root_.MvPolynomial.decomposition.decompose'_apply]
        exact (mem_veroneseSubalgebra_iff.mp y.2) (d 0 + d 1)
          fun h2 ↦ hodd (even_iff_two_dvd.mpr h2)
      have hdeg : d.degree = d 0 + d 1 := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]; simp
      have hc0 := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff d) hcomp
      rw [coeff_homogeneousComponent, ite_eq_left hdeg] at hc0
      exact _root_.MvPolynomial.mem_support_iff.mp hd hc0
    (conv_rhs => rw [(y : MvPolynomial (Fin 2) R).as_sum]); conv_lhs => rw [y.1.as_sum]
    rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [veroneseInvLinear_monomial hu d _, ite_eq_left (hy_even d hd)]
    change conicVeronesePolyHom u (C (y.1.coeff d * (↑hu.unit⁻¹ : R) ^ (d 0 / 2)) *
      X 0 ^ (d 0 / 2) * X 1 ^ (d 1 / 2) * X 2 ^ (d 0 % 2)) = _
    simp only [conicVeronesePolyHom, map_mul, map_pow, aeval_C, aeval_X,
      _root_.MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_pow, ← pow_mul]
    have hexp1 : 2 * (d 1 / 2) + d 0 % 2 = d 1 := by obtain ⟨k, hk⟩ := hy_even d hd; omega
    have hC : C (↑hu.unit⁻¹ : R) ^ (d 0 / 2) * C u ^ (d 0 / 2) = (1 : MvPolynomial (Fin 2) R) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← mul_pow, hu.val_inv_mul, one_pow, map_one]
    conv_rhs => rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      ← Nat.div_add_mod (d 0) 2, ← hexp1, pow_add (X 0), pow_add (X 1)]
    calc _ = C (y.1.coeff d) * (C (↑hu.unit⁻¹ : R) ^ (d 0 / 2) * C u ^ (d 0 / 2)) *
          ((X 0 : MvPolynomial (Fin 2) R) ^ (2 * (d 0 / 2)) * X 0 ^ (d 0 % 2) *
            (X 1 ^ (2 * (d 1 / 2)) * X 1 ^ (d 0 % 2))) := by ring
      _ = _ := by rw [hC, mul_one]

/-- Graded $R$-algebra isomorphism $R[X_0, X_1, X_2] / (Q_u) \simeq_R R[S_0, S_1]^{(2)}$. -/
def conicQuotientVeroneseAlgEquiv {u : R} (hu : IsUnit u) : (MvPolynomial (Fin 3) R ⧸
        (ideal (MvPolynomial.isHomogeneous_conicFiberForm R u)).toIdeal) ≃ₐ[R]
      veroneseSubalgebra (homogeneousSubmodule (Fin 2) R) 2 :=
  AlgEquiv.ofBijective (Ideal.Quotient.liftₐ _ ((aeval ![C u * X 0 ^ 2, X 1 ^ 2, X 0 * X 1]
    ).codRestrict _ (by exact conicVeronesePolyHom_mem_veroneseSubalgebra u)) (by
      intro p hp; apply Subtype.ext; rw [toIdeal_ideal] at hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      change conicVeronesePolyHom u _ = 0; simp [conicVeronesePolyHom_conicFiberForm]))
    (by exact bijective_conicQuotientToVeronese hu)

/-- Definitional evaluation formula for `conicQuotientVeroneseAlgEquiv` on quotient classes. -/
theorem conicQuotientVeroneseAlgEquiv_def {u : R} (hu : IsUnit u) (p : MvPolynomial (Fin 3) R) :
    (conicQuotientVeroneseAlgEquiv hu (Ideal.Quotient.mk _ p) : MvPolynomial (Fin 2) R) =
      aeval ![C u * X 0 ^ 2, X 1 ^ 2, X 0 * X 1] p := rfl

/-- `conicQuotientVeroneseAlgEquiv` maps degree-$n$ classes into `veroneseGrading _ 2 n`. -/
theorem conicQuotientVeroneseAlgEquiv_mem_veroneseGrading {u : R} (hu : IsUnit u) (n : ℕ)
    (x : MvPolynomial (Fin 3) R ⧸
      (ideal (MvPolynomial.isHomogeneous_conicFiberForm R u)).toIdeal)
    (hx : x ∈ (ideal
      (MvPolynomial.isHomogeneous_conicFiberForm R u)).quotientGrading n) :
    conicQuotientVeroneseAlgEquiv hu x ∈
      veroneseGrading (homogeneousSubmodule (Fin 2) R) 2 n := by
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  rw [mem_veroneseGrading_iff, conicQuotientVeroneseAlgEquiv_def,
    mem_homogeneousSubmodule]
  exact isHomogeneous_conicVeronesePolyHom_of_isHomogeneous u ((mem_homogeneousSubmodule n p).mp hp)

/-- `conicQuotientVeroneseAlgEquiv` maps the class of $X_0$ to $u S_0^2$. -/
@[simp, grind =] theorem coe_conicQuotientVeroneseAlgEquiv_mk_X_zero {u : R} (hu : IsUnit u) :
    (conicQuotientVeroneseAlgEquiv hu (Ideal.Quotient.mk _ (X 0)) : MvPolynomial (Fin 2) R) =
      C u * X 0 ^ 2 := by simp [conicQuotientVeroneseAlgEquiv_def]

/-- `conicQuotientVeroneseAlgEquiv` maps the class of $X_1$ to $S_1^2$. -/
@[simp, grind =] theorem coe_conicQuotientVeroneseAlgEquiv_mk_X_one {u : R} (hu : IsUnit u) :
    (conicQuotientVeroneseAlgEquiv hu (Ideal.Quotient.mk _ (X 1)) : MvPolynomial (Fin 2) R) =
      X 1 ^ 2 := by simp [conicQuotientVeroneseAlgEquiv_def]

/-- `conicQuotientVeroneseAlgEquiv` maps the class of $X_2$ to $S_0 S_1$. -/
@[simp, grind =] theorem coe_conicQuotientVeroneseAlgEquiv_mk_X_two {u : R} (hu : IsUnit u) :
    (conicQuotientVeroneseAlgEquiv hu (Ideal.Quotient.mk _ (X 2)) : MvPolynomial (Fin 2) R) =
      X 0 * X 1 := by simp [conicQuotientVeroneseAlgEquiv_def]

/-- The inverse of `conicQuotientVeroneseAlgEquiv` maps $C(u) S_0^2$ to the class of $X_0$. -/
@[simp, grind =] theorem conicQuotientVeroneseAlgEquiv_symm_C_mul_X_zero_sq {u : R} (hu : IsUnit u)
    (h : C u * X 0 ^ 2 ∈ veroneseSubalgebra (homogeneousSubmodule (Fin 2) R) 2) :
    (conicQuotientVeroneseAlgEquiv hu).symm ⟨C u * X 0 ^ 2, h⟩ = Ideal.Quotient.mk _ (X 0) :=
  (conicQuotientVeroneseAlgEquiv hu).injective (Subtype.ext (by simp))

/-- The inverse of `conicQuotientVeroneseAlgEquiv` maps $u \cdot S_0^2$ to the class of $X_0$. -/
@[simp, grind =] theorem conicQuotientVeroneseAlgEquiv_symm_smul_X_zero_sq {u : R} (hu : IsUnit u)
    (h : u • X 0 ^ 2 ∈ veroneseSubalgebra (homogeneousSubmodule (Fin 2) R) 2) :
    (conicQuotientVeroneseAlgEquiv hu).symm ⟨u • X 0 ^ 2, h⟩ = Ideal.Quotient.mk _ (X 0) :=
  (conicQuotientVeroneseAlgEquiv hu).injective (Subtype.ext (by simp [_root_.Algebra.smul_def]))

/-- The inverse of `conicQuotientVeroneseAlgEquiv` maps $S_0^2$ to $u^{-1} \cdot [X_0]$. -/
@[simp, grind =] theorem conicQuotientVeroneseAlgEquiv_symm_X_zero_sq {u : R} (hu : IsUnit u)
    (h : X 0 ^ 2 ∈ veroneseSubalgebra (homogeneousSubmodule (Fin 2) R) 2) :
    (conicQuotientVeroneseAlgEquiv hu).symm ⟨X 0 ^ 2, h⟩ =
      (↑hu.unit⁻¹ : R) • Ideal.Quotient.mk _ (X 0) :=
  (conicQuotientVeroneseAlgEquiv hu).injective (Subtype.ext (by
    rw [map_smul]; simp [_root_.Algebra.smul_def, ← mul_assoc, ← map_mul]))

/-- The inverse of `conicQuotientVeroneseAlgEquiv` maps $S_1^2$ to the class of $X_1$. -/
@[simp, grind =] theorem conicQuotientVeroneseAlgEquiv_symm_X_one_sq {u : R} (hu : IsUnit u)
    (h : X 1 ^ 2 ∈ veroneseSubalgebra (homogeneousSubmodule (Fin 2) R) 2) :
    (conicQuotientVeroneseAlgEquiv hu).symm ⟨X 1 ^ 2, h⟩ = Ideal.Quotient.mk _ (X 1) :=
  (conicQuotientVeroneseAlgEquiv hu).injective (Subtype.ext (by simp))

/-- The inverse of `conicQuotientVeroneseAlgEquiv` maps $S_0 S_1$ to the class of $X_2$. -/
@[simp, grind =] theorem conicQuotientVeroneseAlgEquiv_symm_X_zero_mul_X_one {u : R} (hu : IsUnit u)
    (h : X 0 * X 1 ∈ veroneseSubalgebra (homogeneousSubmodule (Fin 2) R) 2) :
    (conicQuotientVeroneseAlgEquiv hu).symm ⟨X 0 * X 1, h⟩ = Ideal.Quotient.mk _ (X 2) :=
  (conicQuotientVeroneseAlgEquiv hu).injective (Subtype.ext (by simp))

/-- For any commutative ring $R$ and unit $u \in R^\times$, $C_u \cong \mathbb{P}^1_R$ over $R$. -/
def conicIsoProjectiveLine {u : R} (hu : IsUnit u) : projectivePlaneConic R u ≅ projectiveLine R :=
  (Proj.isoOfGradedAlgEquiv (conicQuotientVeroneseAlgEquiv hu)
      (conicQuotientVeroneseAlgEquiv_mem_veroneseGrading hu)) ≪≫
    (veroneseProjIso (homogeneousSubmodule (Fin 2) R) 2).symm ≪≫
    (Proj.isoOfGradedAlgEquiv (ℬ := homogeneousSubmodule (Fin 2) R)
      (_root_.SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 2))) fun n x hx ↦
        (mem_homogeneousSubmodule n _).mpr
          ((_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff _ _ _ n x).mpr hx)).symm

/-- Definitional unfolding of `conicIsoProjectiveLine`. -/
theorem conicIsoProjectiveLine_def {u : R} (hu : IsUnit u) : conicIsoProjectiveLine hu =
    (Proj.isoOfGradedAlgEquiv (conicQuotientVeroneseAlgEquiv hu)
        (conicQuotientVeroneseAlgEquiv_mem_veroneseGrading hu)) ≪≫
      (veroneseProjIso (homogeneousSubmodule (Fin 2) R) 2).symm ≪≫
      (Proj.isoOfGradedAlgEquiv (ℬ := homogeneousSubmodule (Fin 2) R)
        (_root_.SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 2))) fun n x hx ↦
          (mem_homogeneousSubmodule n _).mpr
            ((_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff _ _ _ n x).mpr hx)).symm
  := rfl

/-- `conicIsoProjectiveLine.hom` commutes with the structure morphisms to `Spec R`. -/
@[reassoc] theorem conicIsoProjectiveLine_hom_over {u : R} (hu : IsUnit u) :
    (conicIsoProjectiveLine hu).hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectivePlaneConic R u ↘ Spec (.of R)) := by
  rw [conicIsoProjectiveLine_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, (TauCeti.SymmetricAlgebra.over_eq_projToSpec R _).trans
      ((TauCeti.SymmetricAlgebra.projToSpec_def R _).trans (Proj.toSpecCoeff_def _).symm),
    Proj.isoOfGradedAlgEquiv_inv_toSpecCoeff, veroneseProjIso_inv,
    veroneseProjToProj_toSpecCoeff, Proj.isoOfGradedAlgEquiv_hom_toSpecCoeff]
  exact (HomogeneousIdeal.over_proj_quotientGrading _).symm

/-- `conicIsoProjectiveLine.inv` commutes with the structure morphisms to `Spec R`. -/
@[reassoc] theorem conicIsoProjectiveLine_inv_over {u : R} (hu : IsUnit u) :
    (conicIsoProjectiveLine hu).inv ≫ (projectivePlaneConic R u ↘ Spec (.of R)) =
      (projectiveLine R ↘ Spec (.of R)) := by rw [Iso.inv_comp_eq, conicIsoProjectiveLine_hom_over]

/-- Compatibility of `conicIsoProjectiveLine.hom` with the structure morphisms to `Spec R`. -/
instance instIsOverConicIsoProjectiveLineHom {u : R} (hu : IsUnit u) :
    (conicIsoProjectiveLine hu).hom.IsOver (Spec (.of R)) := ⟨conicIsoProjectiveLine_hom_over hu⟩

/-- Compatibility of `conicIsoProjectiveLine.inv` with the structure morphisms to `Spec R`. -/
instance instIsOverConicIsoProjectiveLineInv {u : R} (hu : IsUnit u) :
    (conicIsoProjectiveLine hu).inv.IsOver (Spec (.of R)) := ⟨conicIsoProjectiveLine_inv_over hu⟩
end ConicVeronese
section FieldFanoConic
variable {k : Type u} [Field k]
/-- Over a field $k$, for every unit $u \in k^\times$, $C_u$ is smooth over $\mathrm{Spec}(k)$. -/
theorem smooth_projectivePlaneConic_of_isUnit {u : k} (hu : IsUnit u) :
    Smooth (projectivePlaneConic k u ↘ Spec (.of k)) :=
  smooth_of_isOpenImmersion k (conicIsoProjectiveLine hu).hom

/-- Over a field $k$, for every nonzero $u \in k$, $C_u$ is smooth over $\mathrm{Spec}(k)$. -/
theorem smooth_projectivePlaneConic_of_ne_zero {u : k} (hu : u ≠ 0) :
    Smooth (projectivePlaneConic k u ↘ Spec (.of k)) :=
  smooth_projectivePlaneConic_of_isUnit (isUnit_iff_ne_zero.mpr hu)

/-- Smoothness instance for `projectivePlaneConic k (u : k)` at any unit `u : kˣ`. -/
instance instSmoothProjectivePlaneConicUnits (u : kˣ) :
    Smooth (projectivePlaneConic k (u : k) ↘ Spec (.of k)) :=
  smooth_projectivePlaneConic_of_isUnit u.isUnit

/-- Over a field $k$, for every unit $u \in k^\times$, $C_u$ is a smooth Fano scheme over $k$. -/
theorem isSmoothFanoOver_projectivePlaneConic_of_isUnit {u : k} (hu : IsUnit u) :
    (projectivePlaneConic k u).IsSmoothFanoOver k :=
  (Scheme.isSmoothFanoOver_congr (conicIsoProjectiveLine hu)).mpr
    (instIsSmoothFanoOverProjectiveLine k)

/-- Over a field $k$, for every nonzero $u \in k$, $C_u$ is a smooth Fano scheme over $k$. -/
theorem isSmoothFanoOver_projectivePlaneConic_of_ne_zero {u : k} (hu : u ≠ 0) :
    (projectivePlaneConic k u).IsSmoothFanoOver k :=
  isSmoothFanoOver_projectivePlaneConic_of_isUnit (isUnit_iff_ne_zero.mpr hu)

/-- `IsSmoothFanoOver k` instance for `projectivePlaneConic k (u : k)` at any unit `u : kˣ`. -/
instance instIsSmoothFanoOverProjectivePlaneConicUnits (u : kˣ) :
    (projectivePlaneConic k (u : k)).IsSmoothFanoOver k :=
  isSmoothFanoOver_projectivePlaneConic_of_isUnit u.isUnit

/-- Over a field $k$, for every unit $u \in k^\times$, $C_u$ admits an index-$2$ ample Fano root. -/
theorem hasAmpleFanoRoot_two_projectivePlaneConic_of_isUnit {u : k} (hu : IsUnit u) :
    let _ := smooth_projectivePlaneConic_of_isUnit hu
    (projectivePlaneConic k u).HasAmpleFanoRoot k 2 := by
  let _ := smooth_projectivePlaneConic_of_isUnit hu
  exact (Scheme.hasAmpleFanoRoot_congr (conicIsoProjectiveLine hu)).mpr
    (hasAmpleFanoRoot_two_projectiveLine k)

/-- Over a field $k$, for every nonzero $u \in k$, $C_u$ admits an index-$2$ ample Fano root. -/
theorem hasAmpleFanoRoot_two_projectivePlaneConic_of_ne_zero {u : k} (hu : u ≠ 0) :
    let _ := smooth_projectivePlaneConic_of_ne_zero hu
    (projectivePlaneConic k u).HasAmpleFanoRoot k 2 :=
  hasAmpleFanoRoot_two_projectivePlaneConic_of_isUnit (isUnit_iff_ne_zero.mpr hu)
end FieldFanoConic
end SmoothGeneralConic
end AlgebraicGeometry
namespace NodeAlgebra
open TauCeti (NodeAlgebra fittingIdeal)
open TauCeti.NodeAlgebra
open PaperLib.NodeAlgebra
section SpecialFiberSingularity
open Module (finrank)
open _root_.IsLocalRing
section OverRing
variable (R : Type*) [CommRing R]
/-- Over nontrivial $R$, the first coordinate $x \in R[x, y] / (x y)$ is nonzero. -/
theorem coord_zero_zero_ne_zero [Nontrivial R] : coord (0 : R) 0 ≠ 0 := by
  simpa [monomialBasis_apply] using (monomialBasis (0 : R)).ne_zero (1 : ℤ)

/-- Over nontrivial $R$, the second coordinate $y \in R[x, y] / (x y)$ is nonzero. -/
theorem coord_zero_one_ne_zero [Nontrivial R] : coord (0 : R) 1 ≠ 0 := by
  simpa [monomialBasis_apply] using (monomialBasis (0 : R)).ne_zero (-1 : ℤ)

/-- In $\mathrm{NodeAlgebra}(R, 0) = R[x, y] / (x y)$, $x y = 0$. -/
theorem coord_zero_zero_mul_coord_zero_one : coord (0 : R) 0 * coord (0 : R) 1 = 0 := by
  rw [coord_zero_mul_coord_one, map_zero]

/-- Over nontrivial $R$, $\mathrm{NodeAlgebra}(R, 0) = R[x, y] / (x y)$ is not a domain. -/
theorem not_isDomain_zero [Nontrivial R] : ¬ IsDomain (NodeAlgebra R 0) := fun _ ↦
  (mul_eq_zero.mp (coord_zero_zero_mul_coord_zero_one R)).elim
    (coord_zero_zero_ne_zero R) (coord_zero_one_ne_zero R)

private def differentialFittingQuotientZeroAlgEquiv :
    (NodeAlgebra R 0 ⧸ fittingIdeal (NodeAlgebra R 0) Ω[NodeAlgebra R 0⁄R] 1) ≃ₐ[R] R :=
  (differentialFittingQuotientEquiv (0 : R)).trans
    ((Ideal.quotientEquivAlgOfEq R Ideal.span_singleton_zero).trans (AlgEquiv.quotientBot R R))
end OverRing
section OverField
variable (k : Type*) [Field k]
private lemma map_comap_maximalIdeal_eq_jacobianIdeal_zero : (((maximalIdeal k).comap
        (_root_.MvPolynomial.constantCoeff : MvPolynomial (Fin 2) k →+* k)).map (mk (0 : k))) =
      jacobianIdeal (0 : k) := by
  have hcomap : ((⊥ : Ideal k).comap
      (_root_.MvPolynomial.constantCoeff : MvPolynomial (Fin 2) k →+* k)) =
      Ideal.span {_root_.MvPolynomial.X 0, _root_.MvPolynomial.X 1} := by
    refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr fun z hz ↦ ?_)
    · rw [Ideal.mem_comap, Ideal.mem_bot] at hp; rw [p.as_sum]; refine Ideal.sum_mem _ fun d hd ↦ ?_
      have hex : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
        by_contra! hall; exact _root_.MvPolynomial.mem_support_iff.mp hd
          (by simpa [_root_.MvPolynomial.constantCoeff,
            show d = 0 from Finsupp.ext fun i ↦ by fin_cases i <;> simp [hall]] using hp)
      rw [_root_.MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      rcases hex with h0 | h1 <;> [obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0;
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h1]
      · rw [hm, pow_succ']; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
      · rw [hm, pow_succ']; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
    · rcases hz with rfl | rfl <;> simp
  rw [maximalIdeal_eq_bot, hcomap, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, mk_X,
    mk_X, jacobianIdeal_def]

/-- Over a field $k$, $\mathfrak{m} = (x, y) \subseteq k[x, y] / (x y)$ is maximal. -/
scoped instance instIsMaximalJacobianIdealZero : (jacobianIdeal (0 : k)).IsMaximal := by
  rw [← map_comap_maximalIdeal_eq_jacobianIdeal_zero k]
  exact TauCeti.isMaximal_map_quotient_X_mul_X_sub_C (zero_mem _)

private instance instFormallyUnramifiedFittingZero : Algebra.FormallyUnramified k
      (NodeAlgebra k 0 ⧸ fittingIdeal (NodeAlgebra k 0) Ω[NodeAlgebra k 0⁄k] 1) :=
  .of_equiv (differentialFittingQuotientZeroAlgEquiv k).symm

/-- At $\mathfrak{m} = (x, y) \subseteq k[x, y] / (x y)$, $\mathfrak{m}$ vanishes at $(0, 0)$. -/
theorem jacobianIdeal_zero_le_ker_lift :
    jacobianIdeal (0 : k) ≤ RingHom.ker (lift (0 : k) (0 : k) 0 (by simp)) := by
  rw [jacobianIdeal_def, Ideal.span_le]; rintro _ (rfl | rfl) <;> simp

/-- Elements outside $\mathfrak{m} = (x, y) \subseteq k[x, y] / (x y)$ are units at $(0, 0)$. -/
theorem primeCompl_jacobianIdeal_zero_le_isUnit_lift : (jacobianIdeal (0 : k)).primeCompl ≤
    (IsUnit.submonoid k).comap (lift (0 : k) (0 : k) 0 (by simp)) := fun s hs ↦
  isUnit_iff_ne_zero.mpr fun h0 ↦ hs <| by
    have hc (i : Fin 2) : Ideal.Quotient.mkₐ k (jacobianIdeal (0 : k)) (coord (0 : k) i) =
        ((Algebra.ofId k _).comp (lift (0 : k) (0 : k) 0 (by simp))) (coord (0 : k) i) := by
      rw [Ideal.Quotient.mkₐ_eq_mk, AlgHom.comp_apply]
      fin_cases i <;> simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (coord_mem_jacobianIdeal _ _)
    have hmem := Ideal.Quotient.eq.mp (AlgHom.congr_fun (hom_ext (0 : k) (hc 0) (hc 1)) s)
    simpa [show (lift (0 : k) (0 : k) 0 (by simp) : NodeAlgebra k 0 →+* k) s = 0 from h0] using hmem

/-- Canonical $k$-isomorphism from the residue field at $(x, y)$ of $k[x, y] / (x y)$ to $k$. -/
def residueFieldLocalizationJacobianZeroAlgEquiv :
    ResidueField (Localization.AtPrime (jacobianIdeal (0 : k))) ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom (Ideal.ResidueField.liftₐ (jacobianIdeal (0 : k))
      (lift (0 : k) (0 : k) 0 (by simp)) (jacobianIdeal_zero_le_ker_lift k)
      (primeCompl_jacobianIdeal_zero_le_isUnit_lift k)) (Algebra.ofId k _) (AlgHom.ext fun _ ↦ by
      simp) (Ideal.ResidueField.algHom_ext <| by
      rw [AlgHom.comp_assoc, Ideal.ResidueField.liftₐ_comp_toAlgHom]
      refine hom_ext (0 : k) ?_ ?_ <;> (simp only [AlgHom.comp_apply, AlgHom.id_apply,
        IsScalarTower.toAlgHom_apply, lift_coord_zero, lift_coord_one, map_zero]; exact
        (Ideal.algebraMap_residueField_eq_zero.mpr (coord_mem_jacobianIdeal (0 : k) _)).symm))

/-- Definitional unfolding of `residueFieldLocalizationJacobianZeroAlgEquiv`. -/
theorem residueFieldLocalizationJacobianZeroAlgEquiv_def
    (x : ResidueField (Localization.AtPrime (jacobianIdeal (0 : k)))) :
    residueFieldLocalizationJacobianZeroAlgEquiv k x =
      Ideal.ResidueField.liftₐ (jacobianIdeal (0 : k)) (lift (0 : k) (0 : k) 0 (by simp))
        (jacobianIdeal_zero_le_ker_lift k) (primeCompl_jacobianIdeal_zero_le_isUnit_lift k) x := rfl

/-- On `algebraMap` images from `NodeAlgebra k 0`, the residue equivalence evaluates at $(0, 0)$. -/
@[simp, grind =] theorem residueFieldLocalizationJacobianZeroAlgEquiv_algebraMap
    (y : NodeAlgebra k 0) : residueFieldLocalizationJacobianZeroAlgEquiv k
      (algebraMap (NodeAlgebra k 0) (ResidueField (Localization.AtPrime (jacobianIdeal (0 : k)))) y)
      = lift (0 : k) (0 : k) 0 (by simp) y :=
  Ideal.ResidueField.liftₐ_algebraMap _ _ _ (primeCompl_jacobianIdeal_zero_le_isUnit_lift k) y

/-- On localized residue images from `NodeAlgebra k 0`, the equivalence evaluates at $(0, 0)$. -/
@[simp, grind =] theorem residueFieldLocalizationJacobianZeroAlgEquiv_residue_algebraMap
    (y : NodeAlgebra k 0) : residueFieldLocalizationJacobianZeroAlgEquiv k
      (residue (Localization.AtPrime (jacobianIdeal (0 : k)))
        (algebraMap (NodeAlgebra k 0) (Localization.AtPrime (jacobianIdeal (0 : k))) y)) =
      lift (0 : k) (0 : k) 0 (by simp) y := by
  rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply (NodeAlgebra k 0)
    (Localization.AtPrime (jacobianIdeal (0 : k))),
    residueFieldLocalizationJacobianZeroAlgEquiv_algebraMap]

/-- At $\mathfrak{m} = (x, y) \subseteq k[x, y] / (x y)$, the cotangent residue rank is $2$. -/
theorem finrank_residueField_cotangentSpace_localization_jacobianIdeal_zero :
    finrank (ResidueField (Localization.AtPrime (jacobianIdeal (0 : k))))
      (CotangentSpace (Localization.AtPrime (jacobianIdeal (0 : k)))) = 2 := by
  let 𝔪 := jacobianIdeal (0 : k); let A := Localization.AtPrime 𝔪
  have _ : Algebra.EssFiniteType k A := .comp k (NodeAlgebra k 0) A
  have _ : Algebra.FormallyUnramified k (A ⧸ fittingIdeal A Ω[A⁄k] 1) :=
    TauCeti.formallyUnramified_localization_quotient_fittingIdeal (K := k) 𝔪.primeCompl
  exact TauCeti.finrank_cotangentSpace_eq_two (K := k) <| by
    rw [(KaehlerDifferential.isBaseChange_of_formallyEtale k (NodeAlgebra k 0) A
      ).fittingIdeal_eq_map 1, fittingIdeal_differential_one, ← jacobianIdeal_def]
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      (Localization.AtPrime.map_eq_maximalIdeal (I := 𝔪)).le

/-- The inverse of `residueFieldLocalizationJacobianZeroAlgEquiv` is `algebraMap k _`. -/
@[simp, grind =] theorem residueFieldLocalizationJacobianZeroAlgEquiv_symm_apply (r : k) :
    (residueFieldLocalizationJacobianZeroAlgEquiv k).symm r = algebraMap k _ r := by rfl

/-- At $\mathfrak{m} = (x, y) \subseteq k[x, y] / (x y)$, the Zariski cotangent $k$-rank is $2$. -/
theorem finrank_cotangentSpace_localization_jacobianIdeal_zero :
    finrank k (CotangentSpace (Localization.AtPrime (jacobianIdeal (0 : k)))) = 2 := by
  let A := Localization.AtPrime (jacobianIdeal (0 : k))
  let _ : IsScalarTower k (ResidueField A) (CotangentSpace A) := IsScalarTower.of_algebraMap_smul
    fun c v ↦ by rw [IsScalarTower.algebraMap_apply k A (ResidueField A),
      IsScalarTower.algebraMap_smul (ResidueField A), IsScalarTower.algebraMap_smul A]
  rw [← Module.finrank_mul_finrank k (ResidueField A) (CotangentSpace A),
    (residueFieldLocalizationJacobianZeroAlgEquiv k).toLinearEquiv.finrank_eq, Module.finrank_self,
    one_mul, finrank_residueField_cotangentSpace_localization_jacobianIdeal_zero]

/-- Finite-dimensionality over $k$ of the Zariski cotangent space at the nodal origin. -/
scoped instance instFiniteDimensionalCotangentSpaceLocalizationJacobianZero :
    FiniteDimensional k (CotangentSpace (Localization.AtPrime (jacobianIdeal (0 : k)))) :=
  Module.finite_of_finrank_pos (by simp [finrank_cotangentSpace_localization_jacobianIdeal_zero])

private lemma ringKrullDim_localization_atPrime_congr {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I = J) [I.IsPrime] [J.IsPrime] :
    ringKrullDim (Localization.AtPrime I) = ringKrullDim (Localization.AtPrime J) := by subst h; rfl

/-- Over a field $k$, $(k[x, y] / (x y))_{(x, y)}$ has Krull dimension $1$. -/
theorem ringKrullDim_localization_jacobianIdeal_zero :
    ringKrullDim (Localization.AtPrime (jacobianIdeal (0 : k))) = 1 := by
  have hJ := map_comap_maximalIdeal_eq_jacobianIdeal_zero k
  have _ : (((maximalIdeal k).comap
    (_root_.MvPolynomial.constantCoeff : MvPolynomial (Fin 2) k →+* k)).map (mk (0 : k))).IsPrime :=
    hJ.symm ▸ (instIsMaximalJacobianIdealZero k).isPrime
  rw [← ringKrullDim_localization_atPrime_congr hJ,
    TauCeti.ringKrullDim_localization_quotient_X_mul_X_sub_C (0 : k), ringKrullDim_eq_zero_of_field,
    zero_add]

/-- Over any field $k$, $(k[x, y] / (x y))_{(x, y)}$ is not a regular local ring. -/
theorem not_isRegularLocalRing_localization_jacobianIdeal_zero :
    ¬ IsRegularLocalRing (Localization.AtPrime (jacobianIdeal (0 : k))) := by
  intro hreg; have hdim := (_root_.IsRegularLocalRing.iff_finrank_cotangentSpace
    (Localization.AtPrime (jacobianIdeal (0 : k)))).mp hreg
  rw [finrank_residueField_cotangentSpace_localization_jacobianIdeal_zero,
    ringKrullDim_localization_jacobianIdeal_zero] at hdim; norm_num at hdim

/-- Over any field $k$, $k[x, y] / (x y)$ is not smooth over $k$ at $\mathfrak{m} = (x, y)$. -/
theorem not_isSmoothAt_jacobianIdeal_zero : ¬ Algebra.IsSmoothAt k (jacobianIdeal (0 : k)) := by
  intro hsm; let 𝔪 := jacobianIdeal (0 : k); let A := Localization.AtPrime 𝔪
  have _ : Algebra.EssFiniteType k A := .comp k (NodeAlgebra k 0) A
  have _ : Algebra.FormallySmooth k A := hsm
  exact not_isRegularLocalRing_localization_jacobianIdeal_zero k
    (TauCeti.IsRegularLocalRing.of_formallySmooth (R := k) (S := A))
end OverField
end SpecialFiberSingularity
/-! ### 4. Total-Space Flatness, Punctured Laurent Smoothness, and Rank-One Tjurina Module -/
section TotalSpaceAndPuncturedSmoothing
variable (R : Type*) [CommRing R]
/-- Base $R$-algebra structure on $\mathrm{NodeAlgebra}(R[t], p)$ induced along $R \to R[t]$. -/
scoped instance instAlgebraBasePolynomial (p : R[X]) : Algebra R (NodeAlgebra R[X] p) :=
  Algebra.compHom (NodeAlgebra R[X] p) (algebraMap R R[X])

/-- Scalar tower $R \to R[t] \to \mathrm{NodeAlgebra}(R[t], p)$. -/
scoped instance instIsScalarTowerBasePolynomial (p : R[X]) :
    IsScalarTower R R[X] (NodeAlgebra R[X] p) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Over any commutative ring $R$, $R[t][x, y] / (x y - t)$ is a free $R[t]$-module. -/
theorem free_polynomial_X : Module.Free R[X] (NodeAlgebra R[X] Polynomial.X) := inferInstance

/-- Over any commutative ring $R$, $R[t][x, y] / (x y - t)$ is flat over $R[t]$. -/
theorem flat_polynomial_X : Module.Flat R[X] (NodeAlgebra R[X] Polynomial.X) := inferInstance

/-- Canonical $R$-isomorphism $R[t][x, y] / (x y - t) \simeq_R R[x, y]$ via $t \mapsto x y$. -/
def totalSpaceAlgEquiv : NodeAlgebra R[X] Polynomial.X ≃ₐ[R] MvPolynomial (Fin 2) R :=
  let φ : R[X] →ₐ[R] MvPolynomial (Fin 2) R :=
    Polynomial.aeval (_root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1)
  let _ : Algebra R[X] (MvPolynomial (Fin 2) R) := φ.toRingHom.toAlgebra
  let _ : IsScalarTower R R[X] (MvPolynomial (Fin 2) R) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let fwdL : NodeAlgebra R[X] Polynomial.X →ₐ[R[X]] MvPolynomial (Fin 2) R :=
    lift (Polynomial.X : R[X]) (_root_.MvPolynomial.X 0) (_root_.MvPolynomial.X 1)
      (by change _root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1 = φ Polynomial.X; simp [φ])
  AlgEquiv.ofAlgHom (fwdL.restrictScalars R) (_root_.MvPolynomial.aeval (coord (Polynomial.X : R[X])
    )) (_root_.MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [fwdL,
      AlgHom.coe_restrictScalars']) (AlgHom.ext fun z ↦ by
      have hcoord (i : Fin 2) : fwdL (coord Polynomial.X i) = _root_.MvPolynomial.X i := by
        rw [lift_coord]; fin_cases i <;> rfl
      obtain ⟨q, rfl⟩ := mk_surjective (Polynomial.X : R[X]) z
      induction q using _root_.MvPolynomial.induction_on with
      | C p =>
        rw [← _root_.MvPolynomial.algebraMap_eq, AlgHom.commutes]
        change (((_root_.MvPolynomial.aeval (R := R) (coord (Polynomial.X : R[X]))).comp
          (fwdL.restrictScalars R)).comp (IsScalarTower.toAlgHom R R[X] _)) p =
          (IsScalarTower.toAlgHom R R[X] _) p
        refine AlgHom.congr_fun (Polynomial.algHom_ext ?_) p
        simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, AlgHom.coe_restrictScalars',
          AlgHom.commutes]
        change (_root_.MvPolynomial.aeval (coord (Polynomial.X : R[X]))) (φ Polynomial.X) = _
        simp [φ]
      | add f g hf hg => simp only [map_add] at hf hg ⊢; exact congrArg₂ (· + ·) hf hg
      | mul_X f i hf =>
        simp only [map_mul, mk_X] at hf ⊢
        exact congrArg₂ (· * ·) hf (by simp [fwdL, AlgHom.coe_restrictScalars', hcoord]))

/-- Definitional evaluation formula for `totalSpaceAlgEquiv` on `NodeAlgebra.mk` classes. -/
theorem totalSpaceAlgEquiv_def (q : MvPolynomial (Fin 2) R[X]) :
    totalSpaceAlgEquiv R (mk (Polynomial.X : R[X]) q) = _root_.MvPolynomial.eval₂
      (Polynomial.aeval (_root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1)).toRingHom
      ![_root_.MvPolynomial.X 0, _root_.MvPolynomial.X 1] q := by
  let _ : Algebra R[X] (MvPolynomial (Fin 2) R) :=
    (Polynomial.aeval (_root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1)).toRingHom.toAlgebra
  exact lift_mk (Polynomial.X : R[X]) (_root_.MvPolynomial.X 0) (_root_.MvPolynomial.X 1) _ q

/-- `totalSpaceAlgEquiv` maps the coordinate generator `coord Polynomial.X i` to $X_i$. -/
@[simp, grind =] theorem totalSpaceAlgEquiv_coord (i : Fin 2) :
    totalSpaceAlgEquiv R (coord (Polynomial.X : R[X]) i) = _root_.MvPolynomial.X i := by
  rw [← mk_X, totalSpaceAlgEquiv_def, _root_.MvPolynomial.eval₂_X]; fin_cases i <;> rfl

/-- `totalSpaceAlgEquiv` maps a base polynomial $p(t) \in R[t]$ to $p(X_0 X_1)$. -/
@[simp, grind =] theorem totalSpaceAlgEquiv_algebraMap (p : R[X]) :
    totalSpaceAlgEquiv R (algebraMap R[X] (NodeAlgebra R[X] Polynomial.X) p) =
      Polynomial.aeval (_root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1) p := by
  rw [← (mk (Polynomial.X : R[X])).commutes p, _root_.MvPolynomial.algebraMap_eq,
    totalSpaceAlgEquiv_def, _root_.MvPolynomial.eval₂_C]; rfl

/-- Under `totalSpaceAlgEquiv`, the base parameter $t$ maps to the monomial $X_0 X_1$. -/
theorem totalSpaceAlgEquiv_algebraMap_X :
    totalSpaceAlgEquiv R (algebraMap R[X] (NodeAlgebra R[X] Polynomial.X) Polynomial.X) =
      _root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1 := by simp

/-- The inverse of `totalSpaceAlgEquiv` maps $X_i$ to `coord Polynomial.X i`. -/
@[simp, grind =] theorem totalSpaceAlgEquiv_symm_X (i : Fin 2) :
    (totalSpaceAlgEquiv R).symm (_root_.MvPolynomial.X i) = coord (Polynomial.X : R[X]) i :=
  _root_.MvPolynomial.aeval_X _ i

/-- Over $S = R[t, t^{-1}]$, $S[x, y] / (x y - t) \simeq_S S[T, T^{-1}]$ via $(T, t T^{-1})$. -/
def puncturedFamilyLaurentEquiv :
    NodeAlgebra R[T;T⁻¹] (LaurentPolynomial.T 1) ≃ₐ[R[T;T⁻¹]] (R[T;T⁻¹])[T;T⁻¹] :=
  laurentEquivOfIsUnit (LaurentPolynomial.isUnit_T 1)

/-- Definitional unfolding of `puncturedFamilyLaurentEquiv`. -/
theorem puncturedFamilyLaurentEquiv_def :
    puncturedFamilyLaurentEquiv R = laurentEquivOfIsUnit (LaurentPolynomial.isUnit_T 1) := by rfl

/-- `puncturedFamilyLaurentEquiv` maps the first nodal coordinate $x$ to $T$. -/
@[simp, grind =] theorem puncturedFamilyLaurentEquiv_coord_zero :
    puncturedFamilyLaurentEquiv R (coord (LaurentPolynomial.T 1 : R[T;T⁻¹]) 0) =
      LaurentPolynomial.T 1 := by simp [puncturedFamilyLaurentEquiv_def]

/-- `puncturedFamilyLaurentEquiv` maps the second nodal coordinate $y$ to $t T^{-1}$. -/
@[simp, grind =] theorem puncturedFamilyLaurentEquiv_coord_one :
    puncturedFamilyLaurentEquiv R (coord (LaurentPolynomial.T 1 : R[T;T⁻¹]) 1) =
      LaurentPolynomial.C (LaurentPolynomial.T 1) * LaurentPolynomial.T (-1) := by
  simp [puncturedFamilyLaurentEquiv_def]

/-- The inverse of `puncturedFamilyLaurentEquiv` maps $T$ to the first nodal coordinate $x$. -/
@[simp, grind =] theorem puncturedFamilyLaurentEquiv_symm_T_one :
    (puncturedFamilyLaurentEquiv R).symm (LaurentPolynomial.T 1) =
      coord (LaurentPolynomial.T 1 : R[T;T⁻¹]) 0 := by simp [puncturedFamilyLaurentEquiv_def]

/-- Over $S = R[t, t^{-1}]$, the punctured nodal family $S[x, y] / (x y - t)$ is smooth over $S$. -/
scoped instance instSmoothPuncturedFamily :
    Algebra.Smooth R[T;T⁻¹] (NodeAlgebra R[T;T⁻¹] (LaurentPolynomial.T 1)) :=
  Algebra.Smooth.of_equiv (puncturedFamilyLaurentEquiv R).symm
end TotalSpaceAndPuncturedSmoothing
end NodeAlgebra
namespace MvPolynomial
section TjurinaNode
open Module (finrank)
section OverCommRing
variable (R : Type*) [CommRing R]
/-- Over a commutative ring $R$, the Jacobian ideal of $X_0 X_1 \in R[X_0, X_1]$ is $(X_0, X_1)$. -/
@[simp, grind =] theorem jacobianIdeal_X_zero_mul_X_one :
    jacobianIdeal (X 0 * X 1 : MvPolynomial (Fin 2) R) = Ideal.span {X 0, X 1} := by
  have hp0 : pderiv 0 (X 0 * X 1 : MvPolynomial (Fin 2) R) = X 1 := by simp [Derivation.leibniz]
  have hp1 : pderiv 1 (X 0 * X 1 : MvPolynomial (Fin 2) R) = X 0 := by simp [Derivation.leibniz]
  refine le_antisymm (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ ?_) (Ideal.span_le.mpr ?_)
  · fin_cases i <;> dsimp
    · rw [hp0]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · rw [hp1]; exact Ideal.subset_span (Set.mem_insert _ _)
  · rintro z (rfl | rfl)
    · exact Set.mem_of_eq_of_mem hp1.symm
        (RingTheory.derivation_mem_jacobianIdeal (pderiv (R := R)) (X 0 * X 1) 1)
    · exact Set.mem_of_eq_of_mem hp0.symm
        (RingTheory.derivation_mem_jacobianIdeal (pderiv (R := R)) (X 0 * X 1) 0)

/-- Over a commutative ring $R$, the Tjurina ideal of $X_0 X_1 \in R[X_0, X_1]$ is $(X_0, X_1)$. -/
@[simp, grind =] theorem tjurinaIdeal_X_zero_mul_X_one :
    tjurinaIdeal (X 0 * X 1 : MvPolynomial (Fin 2) R) = Ideal.span {X 0, X 1} :=
  (RingTheory.tjurinaIdeal_eq_jacobianIdeal_iff.mpr (by
    change X 0 * X 1 ∈ jacobianIdeal (X 0 * X 1); rw [jacobianIdeal_X_zero_mul_X_one]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))).trans
    (jacobianIdeal_X_zero_mul_X_one R)

/-- Canonical $R$-algebra isomorphism identifying the Tjurina algebra of $X_0 X_1$ with $R$. -/
def tjurinaNodeAlgEquiv : TjurinaAlgebra (X 0 * X 1 : MvPolynomial (Fin 2) R) ≃ₐ[R] R :=
  (RingTheory.milnorEquivTjurinaOfEuler (c := fun _ ↦ X 0) (s := {0}) isUnit_one
    (by simp [Derivation.leibniz, pderiv_X])).symm.trans
    (AlgEquiv.ofAlgHom (RingTheory.liftMilnor (pderiv (R := R)) (X 0 * X 1) (aeval (0 : Fin 2 → R))
        (fun i ↦ by fin_cases i <;> simp [Derivation.leibniz, pderiv_X])) (Algebra.ofId R _)
      (AlgHom.ext fun r ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, Algebra.ofId_apply,
          ← (mkMilnor (X 0 * X 1 : MvPolynomial (Fin 2) R)).commutes r]
        change RingTheory.liftMilnor _ _ _ _ (mkMilnor (X 0 * X 1) _) = r
        rw [RingTheory.liftMilnor_mkMilnor, AlgHom.commutes, Algebra.algebraMap_self]; rfl)
      (RingTheory.milnorAlgebra_algHom_ext <| algHom_ext fun i ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, RingTheory.liftMilnor_mkMilnor, aeval_X,
          Pi.zero_apply, map_zero]
        exact (RingTheory.mkMilnor_eq_zero_iff.mpr (by
          change X i ∈ jacobianIdeal (X 0 * X 1); rw [jacobianIdeal_X_zero_mul_X_one]
          fin_cases i <;> exact Ideal.subset_span (by simp))).symm))

/-- Definitional unfolding of `tjurinaNodeAlgEquiv`. -/
theorem tjurinaNodeAlgEquiv_def (z : TjurinaAlgebra (X 0 * X 1 : MvPolynomial (Fin 2) R)) :
    tjurinaNodeAlgEquiv R z = RingTheory.liftMilnor (pderiv (R := R)) (X 0 * X 1)
      (aeval (0 : Fin 2 → R)) (fun i ↦ by fin_cases i <;> simp [Derivation.leibniz, pderiv_X])
      ((RingTheory.milnorEquivTjurinaOfEuler (c := fun _ ↦ X 0) (s := {0}) isUnit_one
        (by simp [Derivation.leibniz, pderiv_X])).symm z) := rfl

/-- `tjurinaNodeAlgEquiv` sends the Tjurina class of $p \in R[X_0, X_1]$ to its constant term. -/
@[simp, grind =] theorem tjurinaNodeAlgEquiv_mkTjurina (p : MvPolynomial (Fin 2) R) :
    tjurinaNodeAlgEquiv R (mkTjurina (X 0 * X 1) p) = constantCoeff p := by
  rw [tjurinaNodeAlgEquiv_def, RingTheory.milnorEquivTjurinaOfEuler_symm_mkTjurina,
    RingTheory.liftMilnor_mkMilnor]
  induction p using MvPolynomial.induction_on <;> simp [*]

/-- The inverse of `tjurinaNodeAlgEquiv` sends $r \in R$ to its `algebraMap` image. -/
@[simp, grind =] theorem tjurinaNodeAlgEquiv_symm_apply (r : R) : (tjurinaNodeAlgEquiv R).symm r =
      algebraMap R (TjurinaAlgebra (X 0 * X 1 : MvPolynomial (Fin 2) R)) r :=
  (tjurinaNodeAlgEquiv R).injective (by simp [AlgEquiv.commutes])

/-- The Tjurina algebra of the node $X_0 X_1 \in R[X_0, X_1]$ is a free $R$-module. -/
scoped instance instModuleFreeTjurinaNode :
    Module.Free R (TjurinaAlgebra (X 0 * X 1 : MvPolynomial (Fin 2) R)) :=
  Module.Free.of_equiv (tjurinaNodeAlgEquiv R).symm.toLinearEquiv

/-- The Tjurina algebra of the node $X_0 X_1 \in R[X_0, X_1]$ is a finite $R$-module. -/
scoped instance instModuleFiniteTjurinaNode :
    Module.Finite R (TjurinaAlgebra (X 0 * X 1 : MvPolynomial (Fin 2) R)) :=
  Module.Finite.equiv (tjurinaNodeAlgEquiv R).symm.toLinearEquiv
end OverCommRing
/-- Over a ring $R$ with `StrongRankCondition`, the Tjurina module of $X_0 X_1$ has rank $1$. -/
@[simp, grind =] theorem finrank_tjurinaNode (R : Type*) [CommRing R] [StrongRankCondition R] :
    finrank R (TjurinaAlgebra (X 0 * X 1 : MvPolynomial (Fin 2) R)) = 1 :=
  (tjurinaNodeAlgEquiv R).toLinearEquiv.finrank_eq.trans (Module.finrank_self R)

/-- Over any field $k$, the Tjurina number of the node $X_0 X_1 \in k[X_0, X_1]$ is $1$. -/
@[simp, grind =] theorem tjurinaNumber_X_zero_mul_X_one (k : Type*) [Field k] :
    tjurinaNumber (X 0 * X 1 : MvPolynomial (Fin 2) k) = 1 :=
  (RingTheory.tjurinaNumber_def _ _).trans
    ((tjurinaNodeAlgEquiv k).toLinearEquiv.length_eq.trans (Module.length_eq_one k k))
end TjurinaNode
end MvPolynomial
/-! ### 5. Non-Vacuity and Fiber Separation Witnesses over $\mathbb{Q}$ -/
namespace AlgebraicGeometry
open scoped NodeAlgebra
/-- Non-vacuity and fiber-dichotomy witness over $\mathbb{Q}$: $C_1$ is nonempty and smooth Fano,
while $\mathbb{Q}[x, y] / (x y)$ is a nontrivial non-domain with cotangent dimension $2$ at $(x, y)$
and Tjurina rank $1$. -/
theorem conic_toric_smoothing_rat_witness :
    Nonempty (projectivePlaneConic ℚ 1) ∧ (projectivePlaneConic ℚ 1).IsSmoothFanoOver ℚ ∧
      Nontrivial (TauCeti.NodeAlgebra ℚ 0) ∧ ¬ IsDomain (TauCeti.NodeAlgebra ℚ 0) ∧
      Module.finrank ℚ (IsLocalRing.CotangentSpace
        (Localization.AtPrime (TauCeti.NodeAlgebra.jacobianIdeal (0 : ℚ)))) = 2 ∧
      Module.finrank ℚ (MvPolynomial.TjurinaAlgebra
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)) = 1 :=
  let hfano := isSmoothFanoOver_projectivePlaneConic_of_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0)
  ⟨hfano.nonempty, hfano, inferInstance, NodeAlgebra.not_isDomain_zero ℚ,
    NodeAlgebra.finrank_cotangentSpace_localization_jacobianIdeal_zero ℚ,
    MvPolynomial.finrank_tjurinaNode ℚ⟩
end AlgebraicGeometry
end
