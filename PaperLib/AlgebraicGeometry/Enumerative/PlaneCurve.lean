/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing
public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.KleinQuartic

/-!
# Plücker Dual Curve Formulas, Blowup Segre Integrals, and Steiner's $3264$ Conics

This module formalizes classical enumerative geometry in the projective plane $\mathbb{P}^2$,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
Plücker's biduality calculus relating the degree, geometric genus, ordinary nodes, ordinary cusps,
total inflection points, and bitangents of a plane curve (together with scheme-theoretic bridges to
the cohomological genus `AlgebraicGeometry.Scheme.genus` of smooth projective plane curves and the
Klein quartic in `TauCeti`), Fulton's blowup Segre intersection functional on polynomial extensions
$A[E]$ over Grothendieck projective bundle algebras, and Chasles's resolution of Steiner's
five-conic tangency problem ($3264$ smooth conics tangent to five general conics) on the blowup of
$\mathbb{P}^5$ along the Veronese surface of double lines.

## Main definitions

* `AlgebraicGeometry.pluckerDualClass`, `AlgebraicGeometry.pluckerFlexCount`,
  `AlgebraicGeometry.pluckerBitangentCount`, `AlgebraicGeometry.IsPluckerAdmissible`,
  `AlgebraicGeometry.pluckerDualEquiv`: Plücker's dual degree $d^\vee$, inflection count
  $f_{\mathrm{Pl}}$, bitangent count $b_{\mathrm{Pl}}$, genus–singularity admissibility relation
  $2g + 2\delta + 2\kappa = (d - 1)(d - 2)$ over $\mathbb{Z}$, and projective biduality as an
  explicit involution on $\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}$.
* `AlgebraicGeometry.ProjectiveBundle.blowupMonomialIntegral`,
  `AlgebraicGeometry.ProjectiveBundle.blowupMonomialLinearMap`,
  `AlgebraicGeometry.ProjectiveBundle.blowupIntegral`: Fulton's piecewise Segre-class integral of
  $a \cdot E^k$ and its $R$-linear extension $\int_{\mathrm{Bl}} : A[E] \to_R R$ for an arbitrary
  codimension-$r$ center with normal Chern tuple $c_N : \mathrm{Fin}\, r \to B$.
* `AlgebraicGeometry.ProjectiveBundle.veronesePullback`,
  `AlgebraicGeometry.ProjectiveBundle.veroneseNormalChern`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral`,
  `AlgebraicGeometry.ProjectiveBundle.conicPointClass`,
  `AlgebraicGeometry.ProjectiveBundle.conicLineClass`,
  `AlgebraicGeometry.ProjectiveBundle.conicTangencyClass`: the Veronese blowup model of complete
  conics over any commutative ring $R$.

## Main results

* `AlgebraicGeometry.even_pluckerDualClass_mul_sub_pluckerFlexCount`,
  `AlgebraicGeometry.two_mul_pluckerBitangentCount`,
  `AlgebraicGeometry.existsUnique_two_mul_eq_plucker`: parity of the Plücker bitangent numerator
  and exact division by $2$ over $\mathbb{Z}$.
* `AlgebraicGeometry.pluckerDualClass_zero_zero`,
  `AlgebraicGeometry.pluckerFlexCount_zero_zero`,
  `AlgebraicGeometry.two_mul_pluckerBitangentCount_zero_zero`,
  `AlgebraicGeometry.plucker_smooth_conic`, `AlgebraicGeometry.plucker_smooth_cubic`,
  `AlgebraicGeometry.plucker_smooth_quartic`: smooth-curve formulas and evaluations for conics,
  cubics, and quartics ($28$ bitangents).
* `TauCeti.AlgebraicGeometry.projectivePlaneCurve.isPluckerAdmissible_genus`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.isPluckerAdmissible_kleinQuartic`: scheme-level
  Plücker admissibility of the cohomological genus $\dim_k H^1(C, \mathcal{O}_C)$ for any smooth
  projective plane curve of degree $d \ge 1$ over a field $k$, specialized to the Klein quartic away
  from characteristic $7$.
* `AlgebraicGeometry.pluckerDualClass_bidual`, `AlgebraicGeometry.pluckerFlexCount_bidual`,
  `AlgebraicGeometry.pluckerBitangentCount_bidual`, `AlgebraicGeometry.pluckerDualEquiv_involutive`,
  `AlgebraicGeometry.isPluckerAdmissible_bidual_iff`: Plücker biduality involution and invariance
  of admissibility.
* `AlgebraicGeometry.ProjectiveBundle.veronese_normal_chern_relation`,
  `AlgebraicGeometry.ProjectiveBundle.segreClass_veroneseNormalChern_zero`,
  `AlgebraicGeometry.ProjectiveBundle.segreClass_veroneseNormalChern_one`,
  `AlgebraicGeometry.ProjectiveBundle.segreClass_veroneseNormalChern_two`: Veronese normal Chern
  relation and Segre classes $(1, -9H, 51H^2)$.
* `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_pow_five_zero`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_pow_four_one`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_pow_three_two`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_pow_two_three`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_pow_one_four`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_pow_zero_five`: exceptional monomial
  integrals $(1, 0, 0, 4, 18, 51)$.
* `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_char_five_zero`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_char_four_one`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_char_three_two`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_char_two_three`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_char_one_four`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_char_zero_five`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_point_line_duality`: the six
  characteristic numbers $(1, 2, 4, 4, 2, 1)$ of complete conics and projective duality
  $p \leftrightarrow l$.
* `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_six_smul_point_pow_five`,
  `AlgebraicGeometry.ProjectiveBundle.completeConicIntegral_conicTangencyClass_pow_five`: Steiner's
  naive count $7776$ and Chasles–Steiner's five-conic count $\int_{\mathrm{Bl}} t^5 = 3264$.

## References

* D. Eisenbud and J. Harris, *3264 and All That: A Second Course in Algebraic Geometry*, Cambridge
  University Press, 2016, `doi:10.1017/cbo9781139062046`.
* W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998, `doi:10.1007/978-1-4612-1700-8`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977,
  `doi:10.1007/978-1-4757-3849-0`.
* S. L. Kleiman and D. Laksov, *Schubert Calculus*, Amer. Math. Monthly **79** (1972), no. 10,
  1061–1082, `doi:10.1080/00029890.1972.11993188`.

## Tags

enumerative geometry, plane curve, Plücker formulas, blowup, Segre class, complete conics
-/

public section

namespace AlgebraicGeometry

section Plucker

/-! ### Plücker Characteristics and Projective Biduality -/

/-- Dual degree (class) $d^\vee(d, \delta, \kappa) = d(d - 1) - 2\delta - 3\kappa$ of a plane curve
of degree $d$ with $\delta$ ordinary nodes and $\kappa$ ordinary cusps. -/
def pluckerDualClass (d δ κ : ℤ) : ℤ :=
  d * (d - 1) - 2 * δ - 3 * κ

/-- Defining formula for `pluckerDualClass`. -/
lemma pluckerDualClass_def (d δ κ : ℤ) :
    pluckerDualClass d δ κ = d * (d - 1) - 2 * δ - 3 * κ :=
  (rfl)

/-- Total inflection count $f_{\mathrm{Pl}}(d, \delta, \kappa) = 3d(d - 2) - 6\delta - 8\kappa$ of a
plane curve of degree $d$ with $\delta$ ordinary nodes and $\kappa$ ordinary cusps. -/
def pluckerFlexCount (d δ κ : ℤ) : ℤ :=
  3 * d * (d - 2) - 6 * δ - 8 * κ

/-- Defining formula for `pluckerFlexCount`. -/
lemma pluckerFlexCount_def (d δ κ : ℤ) :
    pluckerFlexCount d δ κ = 3 * d * (d - 2) - 6 * δ - 8 * κ :=
  (rfl)

/-- Plücker bitangent count $b_{\mathrm{Pl}}(d, \delta, \kappa) =
(d^\vee(d^\vee - 1) - d - 3 f_{\mathrm{Pl}}) / 2$ of a plane curve of degree $d$ with $\delta$
ordinary nodes and $\kappa$ ordinary cusps. Because the numerator is always even over $\mathbb{Z}$
(`even_pluckerDualClass_mul_sub_pluckerFlexCount`), Euclidean division by $2$ is exact
(`two_mul_pluckerBitangentCount`). -/
def pluckerBitangentCount (d δ κ : ℤ) : ℤ :=
  (pluckerDualClass d δ κ * (pluckerDualClass d δ κ - 1) - d - 3 * pluckerFlexCount d δ κ) / 2

/-- Defining formula for `pluckerBitangentCount`. -/
lemma pluckerBitangentCount_def (d δ κ : ℤ) :
    pluckerBitangentCount d δ κ =
      (pluckerDualClass d δ κ * (pluckerDualClass d δ κ - 1) - d -
        3 * pluckerFlexCount d δ κ) / 2 :=
  (rfl)

/-- Plücker genus–singularity admissibility predicate
$2g + 2\delta + 2\kappa = (d - 1)(d - 2)$ on $(d, g, \delta, \kappa) \in \mathbb{Z}^4$. -/
def IsPluckerAdmissible (d g δ κ : ℤ) : Prop :=
  2 * g + 2 * δ + 2 * κ = (d - 1) * (d - 2)

/-- Defining formula for `IsPluckerAdmissible`. -/
lemma isPluckerAdmissible_def (d g δ κ : ℤ) :
    IsPluckerAdmissible d g δ κ = (2 * g + 2 * δ + 2 * κ = (d - 1) * (d - 2)) :=
  (rfl)

/-- Characterization of `IsPluckerAdmissible d g δ κ`. -/
@[simp, grind =] lemma isPluckerAdmissible_iff {d g δ κ : ℤ} :
    IsPluckerAdmissible d g δ κ ↔ 2 * g + 2 * δ + 2 * κ = (d - 1) * (d - 2) :=
  Iff.rfl

/-- Smooth quartic $(d, g, \delta, \kappa) = (4, 3, 0, 0)$ is Plücker-admissible. -/
theorem isPluckerAdmissible_smooth_quartic : IsPluckerAdmissible 4 3 0 0 := by
  rw [isPluckerAdmissible_iff]
  decide

/-- Nodal cubic $(d, g, \delta, \kappa) = (3, 0, 1, 0)$ is Plücker-admissible. -/
theorem isPluckerAdmissible_nodal_cubic : IsPluckerAdmissible 3 0 1 0 := by
  rw [isPluckerAdmissible_iff]
  decide

/-- Non-admissibility witness: $(4, 2, 0, 0)$ fails Plücker admissibility. -/
theorem not_isPluckerAdmissible_four_two : ¬ IsPluckerAdmissible 4 2 0 0 := by
  rw [isPluckerAdmissible_iff]
  decide

/-- Non-admissibility witness: $(3, 1, 1, 0)$ fails Plücker admissibility. -/
theorem not_isPluckerAdmissible_three_one_one : ¬ IsPluckerAdmissible 3 1 1 0 := by
  rw [isPluckerAdmissible_iff]
  decide

/-- Positive non-vacuity witness for `IsPluckerAdmissible` on $\mathbb{Z}^4$. -/
theorem exists_isPluckerAdmissible :
    ∃ q : ℤ × ℤ × ℤ × ℤ, IsPluckerAdmissible q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  ⟨(4, 3, 0, 0), isPluckerAdmissible_smooth_quartic⟩

/-- Negative non-tautology witness for `IsPluckerAdmissible` on $\mathbb{Z}^4$. -/
theorem exists_not_isPluckerAdmissible :
    ∃ q : ℤ × ℤ × ℤ × ℤ, ¬ IsPluckerAdmissible q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  ⟨(4, 2, 0, 0), not_isPluckerAdmissible_four_two⟩

/-- For all $(d, \delta, \kappa) \in \mathbb{Z}^3$, the Plücker bitangent numerator
$d^\vee(d^\vee - 1) - d - 3 f_{\mathrm{Pl}}(d, \delta, \kappa)$ is an even integer. -/
theorem even_pluckerDualClass_mul_sub_pluckerFlexCount (d δ κ : ℤ) :
    Even (pluckerDualClass d δ κ * (pluckerDualClass d δ κ - 1) - d -
      3 * pluckerFlexCount d δ κ) := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self (pluckerDualClass d δ κ)
  obtain ⟨n, hn⟩ := Int.even_mul_pred_self d
  refine ⟨m - 9 * n + 4 * d + 9 * δ + 12 * κ, ?_⟩
  rw [pluckerFlexCount_def]
  linear_combination hm - 9 * hn

/-- Exact division identity $2 b_{\mathrm{Pl}}(d, \delta, \kappa) =
d^\vee(d^\vee - 1) - d - 3 f_{\mathrm{Pl}}(d, \delta, \kappa)$ over $\mathbb{Z}$. -/
@[grind =] theorem two_mul_pluckerBitangentCount (d δ κ : ℤ) :
    2 * pluckerBitangentCount d δ κ =
      pluckerDualClass d δ κ * (pluckerDualClass d δ κ - 1) - d -
        3 * pluckerFlexCount d δ κ := by
  rw [pluckerBitangentCount_def]
  obtain ⟨k, hk⟩ := even_pluckerDualClass_mul_sub_pluckerFlexCount d δ κ
  omega

/-- For all $(d, \delta, \kappa) \in \mathbb{Z}^3$, `pluckerBitangentCount d δ κ` is the unique
integer $b \in \mathbb{Z}$ satisfying $2 b = d^\vee(d^\vee - 1) - d - 3 f_{\mathrm{Pl}}$. -/
theorem existsUnique_two_mul_eq_plucker (d δ κ : ℤ) :
    ∃! b : ℤ, 2 * b =
      pluckerDualClass d δ κ * (pluckerDualClass d δ κ - 1) - d -
        3 * pluckerFlexCount d δ κ := by
  refine ⟨pluckerBitangentCount d δ κ, two_mul_pluckerBitangentCount d δ κ, fun b hb ↦ ?_⟩
  have h := two_mul_pluckerBitangentCount d δ κ
  linarith

/-- Dual degree $d^\vee(d, 0, 0) = d(d - 1)$ of a smooth plane curve ($\delta = \kappa = 0$). -/
@[simp, grind =] theorem pluckerDualClass_zero_zero (d : ℤ) :
    pluckerDualClass d 0 0 = d * (d - 1) := by
  rw [pluckerDualClass_def]
  ring

/-- Inflection count $f_{\mathrm{Pl}}(d, 0, 0) = 3d(d - 2)$ of a smooth plane curve
($\delta = \kappa = 0$). -/
@[simp, grind =] theorem pluckerFlexCount_zero_zero (d : ℤ) :
    pluckerFlexCount d 0 0 = 3 * d * (d - 2) := by
  rw [pluckerFlexCount_def]
  ring

/-- Doubled bitangent count $2 b_{\mathrm{Pl}}(d, 0, 0) = d(d - 2)(d - 3)(d + 3)$ of a smooth plane
curve of degree $d \in \mathbb{Z}$. -/
theorem two_mul_pluckerBitangentCount_zero_zero (d : ℤ) :
    2 * pluckerBitangentCount d 0 0 = d * (d - 2) * (d - 3) * (d + 3) := by
  rw [two_mul_pluckerBitangentCount, pluckerDualClass_zero_zero, pluckerFlexCount_zero_zero]
  ring

/-- Plücker characteristics of a smooth plane conic ($d = 2$): $d^\vee = 2$, $f = 0$, $b = 0$. -/
theorem plucker_smooth_conic :
    pluckerDualClass 2 0 0 = 2 ∧ pluckerFlexCount 2 0 0 = 0 ∧ pluckerBitangentCount 2 0 0 = 0 := by
  decide

/-- Plücker characteristics of a smooth plane cubic ($d = 3$): $d^\vee = 6$, $f = 9$ inflection
points, and $b = 0$ bitangents. -/
theorem plucker_smooth_cubic :
    pluckerDualClass 3 0 0 = 6 ∧ pluckerFlexCount 3 0 0 = 9 ∧ pluckerBitangentCount 3 0 0 = 0 := by
  decide

/-- Plücker characteristics of a smooth plane quartic ($d = 4$): $d^\vee = 12$, $f = 24$ inflection
points, and $b = 28$ bitangents. -/
theorem plucker_smooth_quartic :
    pluckerDualClass 4 0 0 = 12 ∧ pluckerFlexCount 4 0 0 = 24 ∧
      pluckerBitangentCount 4 0 0 = 28 := by
  decide

/-- Plücker biduality for the dual degree: $d^\vee(d^\vee, b, f) = d$ for all
$(d, \delta, \kappa) \in \mathbb{Z}^3$. -/
@[simp, grind =] theorem pluckerDualClass_bidual (d δ κ : ℤ) :
    pluckerDualClass (pluckerDualClass d δ κ) (pluckerBitangentCount d δ κ)
      (pluckerFlexCount d δ κ) = d := by
  have hb := two_mul_pluckerBitangentCount d δ κ
  rw [pluckerDualClass_def (pluckerDualClass d δ κ)]
  linarith

/-- Plücker biduality exchanging cusps and flexes: $f_{\mathrm{Pl}}(d^\vee, b, f) = \kappa$ for all
$(d, \delta, \kappa) \in \mathbb{Z}^3$. -/
@[simp, grind =] theorem pluckerFlexCount_bidual (d δ κ : ℤ) :
    pluckerFlexCount (pluckerDualClass d δ κ) (pluckerBitangentCount d δ κ)
      (pluckerFlexCount d δ κ) = κ := by
  have hb := two_mul_pluckerBitangentCount d δ κ
  rw [pluckerFlexCount_def (pluckerDualClass d δ κ)]
  have hlin : 3 * pluckerDualClass d δ κ * (pluckerDualClass d δ κ - 2) -
      6 * pluckerBitangentCount d δ κ - 8 * pluckerFlexCount d δ κ =
      -3 * pluckerDualClass d δ κ + 3 * d + pluckerFlexCount d δ κ := by
    linarith
  rw [hlin, pluckerDualClass_def, pluckerFlexCount_def]
  ring

/-- Plücker biduality exchanging nodes and bitangents: $b_{\mathrm{Pl}}(d^\vee, b, f) = \delta$ for
all $(d, \delta, \kappa) \in \mathbb{Z}^3$. -/
@[simp, grind =] theorem pluckerBitangentCount_bidual (d δ κ : ℤ) :
    pluckerBitangentCount (pluckerDualClass d δ κ) (pluckerBitangentCount d δ κ)
      (pluckerFlexCount d δ κ) = δ := by
  have h2 := two_mul_pluckerBitangentCount (pluckerDualClass d δ κ)
    (pluckerBitangentCount d δ κ) (pluckerFlexCount d δ κ)
  rw [pluckerDualClass_bidual, pluckerFlexCount_bidual] at h2
  have hd : pluckerDualClass d δ κ = d * (d - 1) - 2 * δ - 3 * κ := pluckerDualClass_def d δ κ
  linarith

/-- Projective biduality involution $(d, \delta, \kappa) \mapsto (d^\vee, b_{\mathrm{Pl}},
f_{\mathrm{Pl}})$ as a self-inverse equivalence on
$\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}$. -/
def pluckerDualEquiv : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ where
  toFun t := (pluckerDualClass t.1 t.2.1 t.2.2, pluckerBitangentCount t.1 t.2.1 t.2.2,
    pluckerFlexCount t.1 t.2.1 t.2.2)
  invFun t := (pluckerDualClass t.1 t.2.1 t.2.2, pluckerBitangentCount t.1 t.2.1 t.2.2,
    pluckerFlexCount t.1 t.2.1 t.2.2)
  left_inv t := by
    rcases t with ⟨d, δ, κ⟩
    simp
  right_inv t := by
    rcases t with ⟨d, δ, κ⟩
    simp

/-- Defining formula for `pluckerDualEquiv`. -/
lemma pluckerDualEquiv_def (t : ℤ × ℤ × ℤ) :
    pluckerDualEquiv t = (pluckerDualClass t.1 t.2.1 t.2.2,
      pluckerBitangentCount t.1 t.2.1 t.2.2, pluckerFlexCount t.1 t.2.1 t.2.2) :=
  (rfl)

/-- Evaluation of `pluckerDualEquiv` on `(d, δ, κ)`. -/
@[simp, grind =] lemma pluckerDualEquiv_apply (d δ κ : ℤ) :
    pluckerDualEquiv (d, δ, κ) =
      (pluckerDualClass d δ κ, pluckerBitangentCount d δ κ, pluckerFlexCount d δ κ) :=
  (rfl)

/-- Evaluation of `pluckerDualEquiv.symm` on `(d, δ, κ)`. -/
@[simp, grind =] lemma pluckerDualEquiv_symm_apply (d δ κ : ℤ) :
    pluckerDualEquiv.symm (d, δ, κ) =
      (pluckerDualClass d δ κ, pluckerBitangentCount d δ κ, pluckerFlexCount d δ κ) :=
  (rfl)

/-- `pluckerDualEquiv` is an involution on $\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}$. -/
theorem pluckerDualEquiv_involutive : Function.Involutive pluckerDualEquiv :=
  pluckerDualEquiv.left_inv

/-- `pluckerDualEquiv` is its own inverse. -/
lemma pluckerDualEquiv_symm : pluckerDualEquiv.symm = pluckerDualEquiv :=
  (rfl)

/-- Plücker genus–singularity admissibility is preserved under projective biduality:
$(d, g, \delta, \kappa)$ is Plücker-admissible if and only if
$(d^\vee, g, b_{\mathrm{Pl}}, f_{\mathrm{Pl}})$ is Plücker-admissible. -/
theorem isPluckerAdmissible_bidual_iff (d g δ κ : ℤ) :
    IsPluckerAdmissible (pluckerDualClass d δ κ) g (pluckerBitangentCount d δ κ)
      (pluckerFlexCount d δ κ) ↔ IsPluckerAdmissible d g δ κ := by
  rw [isPluckerAdmissible_iff, isPluckerAdmissible_iff]
  have hb := two_mul_pluckerBitangentCount d δ κ
  have hdiff : (pluckerDualClass d δ κ - 1) * (pluckerDualClass d δ κ - 2) -
      2 * pluckerBitangentCount d δ κ - 2 * pluckerFlexCount d δ κ =
      (d - 1) * (d - 2) - 2 * δ - 2 * κ := by
    have hstep : (pluckerDualClass d δ κ - 1) * (pluckerDualClass d δ κ - 2) -
        2 * pluckerBitangentCount d δ κ - 2 * pluckerFlexCount d δ κ =
        -2 * pluckerDualClass d δ κ + 2 + d + pluckerFlexCount d δ κ := by
      linarith
    rw [hstep, pluckerDualClass_def, pluckerFlexCount_def]
    ring
  constructor <;> intro h <;> linarith

end Plucker

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectivePlaneCurve

section SchemeBridge

/-! ### Scheme-Level Plücker Admissibility of Smooth Projective Plane Curves -/

open _root_.AlgebraicGeometry _root_.TauCeti.AlgebraicGeometry MvPolynomial

universe u

/-- For any smooth projective plane curve $C = \mathrm{Proj}(k[X_0, X_1, X_2] / (G))$ of degree
$d \ge 1$ over a field $k$, its cohomological genus $g = \dim_k H^1(C, \mathcal{O}_C)$ makes
$(d, g, 0, 0)$ Plücker-admissible. -/
theorem isPluckerAdmissible_genus {k : Type u} [Field k] {K : Type*} [Field K] [Algebra k K]
    [IsAlgClosed K] {G : MvPolynomial (Fin 3) k} {d : ℕ} (hd : 1 ≤ d) (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ j, aeval b (pderiv j G) ≠ 0)
    [Fact (Irreducible G)] :
    let _ := isCurveOver hG hsm
    let _ := isDiscreteValuationRing_stalk hG hsm
    let _ := finiteDimensional_cohomology_one_trivial_of_isProper k
      (X := projectivePlaneCurve hG) (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
    IsPluckerAdmissible (d : ℤ) ((projectivePlaneCurve hG).genus k : ℤ) 0 0 := by
  intro _ _ _
  have hg : (projectivePlaneCurve hG).genus k = (d - 1) * (d - 2) / 2 := genus_eq hG hsm
  rw [isPluckerAdmissible_iff, hg]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp
  · have heven : 2 ∣ (d - 1) * (d - 2) := by
      have hconsec : d - 1 = (d - 2) + 1 := by omega
      rw [hconsec, mul_comm]
      exact Even.two_dvd (Nat.even_mul_succ_self (d - 2))
    have hmul : ((2 * ((d - 1) * (d - 2) / 2) : ℕ) : ℤ) = (((d - 1) * (d - 2) : ℕ) : ℤ) :=
      congr_arg Nat.cast (Nat.mul_div_cancel' heven)
    have hd2' : 2 ≤ d := by omega
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub hd,
      Nat.cast_sub hd2'] at hmul
    linarith

/-- Over any field $k$ with $7 \ne 0$, the smooth projective Klein quartic
$X_0^3 X_1 + X_1^3 X_2 + X_2^3 X_0 = 0$ has cohomological genus $3$ and satisfies
`IsPluckerAdmissible 4 (C.genus k) 0 0`. -/
theorem isPluckerAdmissible_kleinQuartic {k : Type u} [Field k] (h7 : (7 : k) ≠ 0) :
    let _ := isCurveOver_kleinQuartic h7
    let _ := isDiscreteValuationRing_stalk (isHomogeneous_kleinQuartic k)
      (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure k) h7)
    let _ := finiteDimensional_cohomology_one_trivial_of_isProper k
      (X := projectivePlaneCurve (isHomogeneous_kleinQuartic k))
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
    (projectivePlaneCurve (isHomogeneous_kleinQuartic k)).genus k = 3 ∧
      IsPluckerAdmissible 4
        ((projectivePlaneCurve (isHomogeneous_kleinQuartic k)).genus k : ℤ) 0 0 := by
  intro _ _ _
  have hg : (projectivePlaneCurve (isHomogeneous_kleinQuartic k)).genus k = 3 :=
    genus_kleinQuartic h7
  refine ⟨hg, ?_⟩
  rw [hg]
  exact isPluckerAdmissible_smooth_quartic

end SchemeBridge

end TauCeti.AlgebraicGeometry.projectivePlaneCurve

namespace AlgebraicGeometry.ProjectiveBundle

section BlowupIntegral

/-! ### Fulton's Blowup Segre Intersection Functional -/

open Polynomial

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {r : ℕ}

/-- Fulton's blowup monomial integral $I_{\mathrm{Bl}}(a, k)$ of $a \cdot E^k$ for an ambient
intersection functional $\int_Y : A \to_R R$, center intersection functional $\int_Z : B \to_R R$,
pullback $i^* : A \to_{\mathrm{Alg}[R]} B$, and codimension-$r$ normal-bundle Chern tuple
$c_N : \mathrm{Fin}\, r \to B$: equal to $\int_Y a$ for $k = 0$, $0$ for $1 \le k < r$, and
$(-1)^{k - 1} \int_Z (i^* a) s_{k - r}(c_N)$ for $r \le k$. -/
noncomputable def blowupMonomialIntegral (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (a : A) (k : ℕ) : R :=
  if k = 0 then intY a
  else if k < r then 0
  else (-1 : R) ^ (k - 1) * intZ (pullback a * segreClass cN (k - r))

/-- Defining formula for `blowupMonomialIntegral`. -/
lemma blowupMonomialIntegral_def (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (a : A) (k : ℕ) :
    blowupMonomialIntegral intY intZ pullback cN a k =
      if k = 0 then intY a
      else if k < r then 0
      else (-1 : R) ^ (k - 1) * intZ (pullback a * segreClass cN (k - r)) :=
  (rfl)

/-- At exceptional exponent `0`, `blowupMonomialIntegral` reduces to `intY a`. -/
@[simp, grind =] lemma blowupMonomialIntegral_zero (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (a : A) :
    blowupMonomialIntegral intY intZ pullback cN a 0 = intY a := by
  simp [blowupMonomialIntegral_def]

/-- For `0 < k < r`, `blowupMonomialIntegral` vanishes. -/
@[simp, grind =] lemma blowupMonomialIntegral_of_lt (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (a : A) {k : ℕ} (hk0 : k ≠ 0) (hkr : k < r) :
    blowupMonomialIntegral intY intZ pullback cN a k = 0 := by
  simp [blowupMonomialIntegral_def, hk0, hkr]

/-- For `k ≠ 0` and `r ≤ k`, `blowupMonomialIntegral` evaluates via `segreClass cN (k - r)`. -/
@[simp, grind =] lemma blowupMonomialIntegral_of_le (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (a : A) {k : ℕ} (hk0 : k ≠ 0) (hrk : r ≤ k) :
    blowupMonomialIntegral intY intZ pullback cN a k =
      (-1 : R) ^ (k - 1) * intZ (pullback a * segreClass cN (k - r)) := by
  rw [blowupMonomialIntegral_def, ite_eq_right hk0, ite_eq_right (not_lt_of_ge hrk)]

/-- $R$-linear blowup monomial functional $a \mapsto I_{\mathrm{Bl}}(a, k)$ in fixed exceptional
degree $k \in \mathbb{N}$. -/
noncomputable def blowupMonomialLinearMap (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (k : ℕ) : A →ₗ[R] R where
  toFun a := blowupMonomialIntegral intY intZ pullback cN a k
  map_add' a₁ a₂ := by
    rw [blowupMonomialIntegral_def, blowupMonomialIntegral_def, blowupMonomialIntegral_def]
    split_ifs
    · exact map_add intY a₁ a₂
    · exact (add_zero 0).symm
    · rw [map_add pullback, right_distrib, map_add intZ, mul_add]
  map_smul' m a := by
    rw [blowupMonomialIntegral_def, blowupMonomialIntegral_def, RingHom.id_apply]
    split_ifs
    · exact map_smul intY m a
    · exact (smul_zero m).symm
    · rw [AlgHom.map_smul_of_tower, smul_mul_assoc, map_smul intZ, smul_eq_mul, smul_eq_mul,
        mul_left_comm]

/-- Evaluation of `blowupMonomialLinearMap` recovers `blowupMonomialIntegral`. -/
@[simp, grind =] lemma blowupMonomialLinearMap_apply (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (k : ℕ) (a : A) :
    blowupMonomialLinearMap intY intZ pullback cN k a =
      blowupMonomialIntegral intY intZ pullback cN a k :=
  (rfl)

/-- Fulton's blowup intersection functional $\int_{\mathrm{Bl}} : A[E] \to_R R$, extending
`blowupMonomialIntegral` $R$-linearly across all polynomials in the exceptional divisor class
$E = X \in A[X]$. -/
noncomputable def blowupIntegral (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) : A[X] →ₗ[R] R where
  toFun p := p.sum fun k a ↦ blowupMonomialIntegral intY intZ pullback cN a k
  map_add' p q := by
    refine Polynomial.sum_add_index p q _ (fun k ↦ ?_) (fun k a₁ a₂ ↦ ?_)
    · exact map_zero (blowupMonomialLinearMap intY intZ pullback cN k)
    · exact map_add (blowupMonomialLinearMap intY intZ pullback cN k) a₁ a₂
  map_smul' m p := by
    rw [RingHom.id_apply, Polynomial.sum_smul_index' (p := p) (b := m)]
    · simp_rw [Polynomial.sum_def]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact map_smul (blowupMonomialLinearMap intY intZ pullback cN k) m (p.coeff k)
    · intro k
      exact map_zero (blowupMonomialLinearMap intY intZ pullback cN k)

/-- Defining formula for `blowupIntegral`. -/
lemma blowupIntegral_def (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (p : A[X]) :
    blowupIntegral intY intZ pullback cN p =
      p.sum fun k a ↦ blowupMonomialIntegral intY intZ pullback cN a k :=
  (rfl)

/-- Evaluation of `blowupIntegral` on a monomial `a * E^k`. -/
@[simp, grind =] lemma blowupIntegral_monomial (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (k : ℕ) (a : A) :
    blowupIntegral intY intZ pullback cN (monomial k a) =
      blowupMonomialIntegral intY intZ pullback cN a k := by
  rw [blowupIntegral_def, sum_monomial_index]
  exact map_zero (blowupMonomialLinearMap intY intZ pullback cN k)

/-- Evaluation of `blowupIntegral` on a constant polynomial `C a`. -/
@[simp, grind =] lemma blowupIntegral_C (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (a : A) :
    blowupIntegral intY intZ pullback cN (C a) = intY a := by
  rw [← monomial_zero_left, blowupIntegral_monomial, blowupMonomialIntegral_zero]

/-- Evaluation of `blowupIntegral` on `C a * X ^ k`. -/
@[simp, grind =] lemma blowupIntegral_C_mul_X_pow (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (a : A) (k : ℕ) :
    blowupIntegral intY intZ pullback cN (C a * X ^ k) =
      blowupMonomialIntegral intY intZ pullback cN a k := by
  rw [C_mul_X_pow_eq_monomial, blowupIntegral_monomial]

/-- Evaluation of `blowupIntegral` on `X ^ k`. -/
@[simp, grind =] lemma blowupIntegral_X_pow (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (k : ℕ) :
    blowupIntegral intY intZ pullback cN (X ^ k) =
      blowupMonomialIntegral intY intZ pullback cN 1 k := by
  have h1 : (X ^ k : A[X]) = C 1 * X ^ k := by simp
  rw [h1, blowupIntegral_C_mul_X_pow]

/-- Evaluation of `blowupIntegral` on `C a * X`. -/
@[simp, grind =] lemma blowupIntegral_C_mul_X (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) (a : A) :
    blowupIntegral intY intZ pullback cN (C a * X) =
      blowupMonomialIntegral intY intZ pullback cN a 1 := by
  simpa using blowupIntegral_C_mul_X_pow intY intZ pullback cN a 1

/-- Evaluation of `blowupIntegral` on `X`. -/
@[simp, grind =] lemma blowupIntegral_X (intY : A →ₗ[R] R) (intZ : B →ₗ[R] R)
    (pullback : A →ₐ[R] B) (cN : Fin r → B) :
    blowupIntegral intY intZ pullback cN X =
      blowupMonomialIntegral intY intZ pullback cN 1 1 := by
  simpa using blowupIntegral_X_pow intY intZ pullback cN 1

end BlowupIntegral

section CompleteConics

/-! ### Veronese Blowup Model of Complete Conics and Steiner's $3264$ Theorem -/

open Polynomial

private lemma grothendieckChernPoly_zero {R : Type*} [CommRing R] (n : ℕ) :
    grothendieckChernPoly (0 : Fin n → R) = X ^ n := by
  ext m
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [coeff_grothendieckChernPoly_lt _ hlt, Pi.zero_apply, mul_zero,
      coeff_X_pow, ite_eq_right (ne_of_lt hlt)]
  · rw [coeff_grothendieckChernPoly_self, coeff_X_pow_self]
  · rw [coeff_grothendieckChernPoly_of_gt _ hgt, coeff_X_pow, ite_eq_right (ne_of_gt hgt)]

private lemma tautologicalClass_zero_pow {R : Type*} [CommRing R] (n : ℕ) :
    tautologicalClass (0 : Fin n → R) ^ n = 0 := by
  have hrel := grothendieck_relation (0 : Fin n → R)
  simpa using hrel

private lemma tautologicalClass_zero_pow_of_ge {R : Type*} [CommRing R] {n m : ℕ} (hnm : n ≤ m) :
    tautologicalClass (0 : Fin n → R) ^ m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add, tautologicalClass_zero_pow, zero_mul]

/-- Veronese pullback homomorphism $i^* : R[P]/(P^6) \to_{\mathrm{Alg}[R]} R[H]/(H^3)$ sending the
hyperplane class $P$ of $\mathbb{P}^5$ to $2 H$ on the Veronese surface $V_2 \cong \mathbb{P}^2$. -/
noncomputable def veronesePullback (R : Type*) [CommRing R] :
    AdjoinRoot (grothendieckChernPoly (0 : Fin 6 → R)) →ₐ[R]
      AdjoinRoot (grothendieckChernPoly (0 : Fin 3 → R)) :=
  AdjoinRoot.liftAlgHom (grothendieckChernPoly (0 : Fin 6 → R))
    (Algebra.ofId R _) (2 • tautologicalClass (0 : Fin 3 → R)) (by
      have hpoly : grothendieckChernPoly (0 : Fin 6 → R) = X ^ 6 := grothendieckChernPoly_zero 6
      rw [hpoly, eval₂_X_pow, smul_pow]
      have hpow : tautologicalClass (0 : Fin 3 → R) ^ 6 = 0 :=
        tautologicalClass_zero_pow_of_ge (by decide : 3 ≤ 6)
      rw [hpow, smul_zero])

/-- Defining formula for `veronesePullback`. -/
lemma veronesePullback_def (R : Type*) [CommRing R] :
    veronesePullback R =
      AdjoinRoot.liftAlgHom (grothendieckChernPoly (0 : Fin 6 → R))
        (Algebra.ofId R _) (2 • tautologicalClass (0 : Fin 3 → R)) (by
          have hpoly : grothendieckChernPoly (0 : Fin 6 → R) = X ^ 6 :=
            grothendieckChernPoly_zero 6
          rw [hpoly, eval₂_X_pow, smul_pow]
          have hpow : tautologicalClass (0 : Fin 3 → R) ^ 6 = 0 :=
            tautologicalClass_zero_pow_of_ge (by decide : 3 ≤ 6)
          rw [hpow, smul_zero]) :=
  (rfl)

/-- The Veronese pullback maps the hyperplane class of $\mathbb{P}^5$ to `2 • H` on
$\mathbb{P}^2$. -/
@[simp, grind =] lemma veronesePullback_tautologicalClass (R : Type*) [CommRing R] :
    veronesePullback R (tautologicalClass (0 : Fin 6 → R)) =
      2 • tautologicalClass (0 : Fin 3 → R) := by
  simp [veronesePullback_def, tautologicalClass_def]

/-- Normal-bundle Chern class tuple $c_N = (9 H, 30 H^2, 0) \in (R[H]/(H^3))^3$ of the Veronese
embedding $i : \mathbb{P}^2 \hookrightarrow \mathbb{P}^5$. -/
noncomputable def veroneseNormalChern (R : Type*) [CommRing R] :
    Fin 3 → AdjoinRoot (grothendieckChernPoly (0 : Fin 3 → R)) :=
  ![9 • tautologicalClass (0 : Fin 3 → R), 30 • tautologicalClass (0 : Fin 3 → R) ^ 2, 0]

/-- Defining formula for `veroneseNormalChern`. -/
lemma veroneseNormalChern_def (R : Type*) [CommRing R] :
    veroneseNormalChern R =
      ![9 • tautologicalClass (0 : Fin 3 → R), 30 • tautologicalClass (0 : Fin 3 → R) ^ 2, 0] :=
  (rfl)

/-- First Chern class $c_1(N_{V_2/\mathbb{P}^5}) = 9 H$. -/
@[simp, grind =] lemma veroneseNormalChern_zero (R : Type*) [CommRing R] :
    veroneseNormalChern R 0 = 9 • tautologicalClass (0 : Fin 3 → R) :=
  (rfl)

/-- Second Chern class $c_2(N_{V_2/\mathbb{P}^5}) = 30 H^2$. -/
@[simp, grind =] lemma veroneseNormalChern_one (R : Type*) [CommRing R] :
    veroneseNormalChern R 1 = 30 • tautologicalClass (0 : Fin 3 → R) ^ 2 :=
  (rfl)

/-- Third Chern class $c_3(N_{V_2/\mathbb{P}^5}) = 0$. -/
@[simp, grind =] lemma veroneseNormalChern_two (R : Type*) [CommRing R] :
    veroneseNormalChern R 2 = 0 :=
  (rfl)

/-- Complete conic intersection functional $\int_{\mathrm{Bl}} : A[E] \to_R R$ on the Veronese
blowup $\mathrm{Bl}_{V_2}(\mathbb{P}^5)$, specialized from `blowupIntegral` with
$A = R[P]/(P^6)$, $B = R[H]/(H^3)$, `veronesePullback R`, and `veroneseNormalChern R`. -/
noncomputable def completeConicIntegral (R : Type*) [CommRing R] :
    Polynomial (AdjoinRoot (grothendieckChernPoly (0 : Fin 6 → R))) →ₗ[R] R :=
  blowupIntegral (relPushforward (0 : Fin 6 → R)) (relPushforward (0 : Fin 3 → R))
    (veronesePullback R) (veroneseNormalChern R)

/-- Defining formula for `completeConicIntegral`. -/
lemma completeConicIntegral_def (R : Type*) [CommRing R] :
    completeConicIntegral R =
      blowupIntegral (relPushforward (0 : Fin 6 → R)) (relPushforward (0 : Fin 3 → R))
        (veronesePullback R) (veroneseNormalChern R) :=
  (rfl)

/-- Point-incidence divisor class $p = P \in A[E]$ of complete conics passing through a fixed point
in $\mathbb{P}^2$. -/
noncomputable def conicPointClass (R : Type*) [CommRing R] :
    Polynomial (AdjoinRoot (grothendieckChernPoly (0 : Fin 6 → R))) :=
  C (tautologicalClass (0 : Fin 6 → R))

/-- Defining formula for `conicPointClass`. -/
lemma conicPointClass_def (R : Type*) [CommRing R] :
    conicPointClass R = C (tautologicalClass (0 : Fin 6 → R)) :=
  (rfl)

/-- Line-tangency divisor class $l = 2 P - E \in A[E]$ of complete conics tangent to a fixed line in
$\mathbb{P}^2$. -/
noncomputable def conicLineClass (R : Type*) [CommRing R] :
    Polynomial (AdjoinRoot (grothendieckChernPoly (0 : Fin 6 → R))) :=
  C (2 • tautologicalClass (0 : Fin 6 → R)) - X

/-- Defining formula for `conicLineClass`. -/
lemma conicLineClass_def (R : Type*) [CommRing R] :
    conicLineClass R = C (2 • tautologicalClass (0 : Fin 6 → R)) - X :=
  (rfl)

/-- Conic-tangency divisor class $t = 6 P - 2 E \in A[E]$ of complete conics tangent to a fixed
smooth conic in $\mathbb{P}^2$. -/
noncomputable def conicTangencyClass (R : Type*) [CommRing R] :
    Polynomial (AdjoinRoot (grothendieckChernPoly (0 : Fin 6 → R))) :=
  C (6 • tautologicalClass (0 : Fin 6 → R)) - 2 • X

/-- Defining formula for `conicTangencyClass`. -/
lemma conicTangencyClass_def (R : Type*) [CommRing R] :
    conicTangencyClass R = C (6 • tautologicalClass (0 : Fin 6 → R)) - 2 • X :=
  (rfl)

/-- Evaluation of `completeConicIntegral` on a constant polynomial `C a`. -/
@[simp, grind =] lemma completeConicIntegral_C (R : Type*) [CommRing R]
    (a : AdjoinRoot (grothendieckChernPoly (0 : Fin 6 → R))) :
    completeConicIntegral R (C a) = relPushforward (0 : Fin 6 → R) a := by
  rw [completeConicIntegral_def, blowupIntegral_C]

/-- Evaluation of `completeConicIntegral` on a monomial `monomial k a`. -/
@[simp, grind =] lemma completeConicIntegral_monomial (R : Type*) [CommRing R] (k : ℕ)
    (a : AdjoinRoot (grothendieckChernPoly (0 : Fin 6 → R))) :
    completeConicIntegral R (monomial k a) =
      blowupMonomialIntegral (relPushforward (0 : Fin 6 → R)) (relPushforward (0 : Fin 3 → R))
        (veronesePullback R) (veroneseNormalChern R) a k := by
  rw [completeConicIntegral_def, blowupIntegral_monomial]

/-- Over any nontrivial commutative ring $R$, the complete conic polynomial ring $A[E]$ over
$A = R[P]/(P^6)$ is nontrivial. -/
theorem nontrivial_completeConicRing (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (Polynomial (AdjoinRoot (grothendieckChernPoly (0 : Fin 6 → R)))) :=
  inferInstance

/-- Over any nontrivial commutative ring $R$, the point-incidence and line-tangency divisor classes
$p$ and $l$ are distinct nonzero elements in $A[E]$, and `completeConicIntegral R` is surjective. -/
theorem conicPointClass_ne_conicLineClass (R : Type*) [CommRing R] [Nontrivial R] :
    conicPointClass R ≠ conicLineClass R ∧
      Function.Surjective (completeConicIntegral R) := by
  refine ⟨fun h ↦ ?_, fun r ↦ ?_⟩
  · have hcoeff := congr_arg (fun q ↦ q.coeff 1) h
    rw [conicPointClass_def, conicLineClass_def] at hcoeff
    simp at hcoeff
  · refine ⟨r • conicPointClass R ^ 5, ?_⟩
    rw [map_smul, conicPointClass_def, ← map_pow, completeConicIntegral_C,
      relPushforward_tautologicalClass_pow_pred, smul_eq_mul, mul_one]

/-- Euler–Veronese normal Chern polynomial relation
$(1 + 2 H)^6 = (1 + H)^3 (1 + 9 H + 30 H^2)$ in $B = R[H]/(H^3)$ over any commutative ring $R$. -/
theorem veronese_normal_chern_relation (R : Type*) [CommRing R] :
    (1 + 2 • tautologicalClass (0 : Fin 3 → R)) ^ 6 =
      (1 + tautologicalClass (0 : Fin 3 → R)) ^ 3 *
        (1 + 9 • tautologicalClass (0 : Fin 3 → R) +
          30 • tautologicalClass (0 : Fin 3 → R) ^ 2) := by
  set H := tautologicalClass (0 : Fin 3 → R)
  have h3 : H ^ 3 = 0 := tautologicalClass_zero_pow 3
  have h4 : H ^ 4 = 0 := tautologicalClass_zero_pow_of_ge (by decide : 3 ≤ 4)
  have h5 : H ^ 5 = 0 := tautologicalClass_zero_pow_of_ge (by decide : 3 ≤ 5)
  have h6 : H ^ 6 = 0 := tautologicalClass_zero_pow_of_ge (by decide : 3 ≤ 6)
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination 42 * h3 + 141 * h4 + 162 * h5 + 64 * h6

/-- Zeroth Segre class $s_0(c_N) = 1$ of the Veronese normal bundle. -/
theorem segreClass_veroneseNormalChern_zero (R : Type*) [CommRing R] :
    segreClass (veroneseNormalChern R) 0 = 1 :=
  segreClass_zero (veroneseNormalChern R)

/-- First Segre class $s_1(c_N) = -9 H$ of the Veronese normal bundle in $R[H]/(H^3)$. -/
@[simp, grind =] theorem segreClass_veroneseNormalChern_one (R : Type*) [CommRing R] :
    segreClass (veroneseNormalChern R) 1 = -(9 • tautologicalClass (0 : Fin 3 → R)) := by
  rw [segreClass_one]
  rfl

/-- Second Segre class $s_2(c_N) = 51 H^2$ of the Veronese normal bundle in $R[H]/(H^3)$. -/
@[simp, grind =] theorem segreClass_veroneseNormalChern_two (R : Type*) [CommRing R] :
    segreClass (veroneseNormalChern R) 2 = 51 • tautologicalClass (0 : Fin 3 → R) ^ 2 := by
  rw [segreClass_two (by decide : 2 ≤ 3)]
  change (9 • tautologicalClass (0 : Fin 3 → R)) ^ 2 -
    30 • tautologicalClass (0 : Fin 3 → R) ^ 2 =
    51 • tautologicalClass (0 : Fin 3 → R) ^ 2
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma relPushforward_fin3_nsmul_sq {R : Type*} [CommRing R] (m : ℕ) :
    relPushforward (0 : Fin 3 → R) (m • tautologicalClass (0 : Fin 3 → R) ^ 2) = (m : R) := by
  rw [map_nsmul, relPushforward_tautologicalClass_pow_pred (c := (0 : Fin 3 → R)), nsmul_one]

/-- Ambient Veronese blowup integral $\int_{\mathrm{Bl}} P^5 = 1$. -/
@[simp, grind =] theorem completeConicIntegral_pow_five_zero (R : Type*) [CommRing R] :
    completeConicIntegral R (C (tautologicalClass (0 : Fin 6 → R)) ^ 5) = 1 := by
  rw [← map_pow, completeConicIntegral_def, blowupIntegral_C]
  exact relPushforward_tautologicalClass_pow_pred (0 : Fin 6 → R)

/-- Sub-codimension vanishing $\int_{\mathrm{Bl}} P^4 E = 0$. -/
@[simp, grind =] theorem completeConicIntegral_pow_four_one (R : Type*) [CommRing R] :
    completeConicIntegral R (C (tautologicalClass (0 : Fin 6 → R)) ^ 4 * X) = 0 := by
  rw [← map_pow, completeConicIntegral_def, blowupIntegral_C_mul_X,
    blowupMonomialIntegral_of_lt _ _ _ _ _ Nat.one_ne_zero (by decide : 1 < 3)]

/-- Sub-codimension vanishing $\int_{\mathrm{Bl}} P^3 E^2 = 0$. -/
@[simp, grind =] theorem completeConicIntegral_pow_three_two (R : Type*) [CommRing R] :
    completeConicIntegral R (C (tautologicalClass (0 : Fin 6 → R)) ^ 3 * X ^ 2) = 0 := by
  rw [← map_pow, completeConicIntegral_def, blowupIntegral_C_mul_X_pow,
    blowupMonomialIntegral_of_lt _ _ _ _ _ (by decide : 2 ≠ 0) (by decide : 2 < 3)]

/-- Exceptional monomial integral $\int_{\mathrm{Bl}} P^2 E^3 = 4$. -/
@[simp, grind =] theorem completeConicIntegral_pow_two_three (R : Type*) [CommRing R] :
    completeConicIntegral R (C (tautologicalClass (0 : Fin 6 → R)) ^ 2 * X ^ 3) = 4 := by
  rw [← map_pow, completeConicIntegral_def, blowupIntegral_C_mul_X_pow,
    blowupMonomialIntegral_of_le _ _ _ _ _ (by decide : 3 ≠ 0) (le_refl 3)]
  have hsub : 3 - 3 = 0 := rfl
  have hsub1 : 3 - 1 = 2 := rfl
  rw [hsub, hsub1, segreClass_veroneseNormalChern_zero, mul_one, map_pow,
    veronesePullback_tautologicalClass, neg_one_sq, one_mul]
  have h4 : (2 • tautologicalClass (0 : Fin 3 → R)) ^ 2 =
      4 • tautologicalClass (0 : Fin 3 → R) ^ 2 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [h4, relPushforward_fin3_nsmul_sq]
  norm_num

/-- Exceptional monomial integral $\int_{\mathrm{Bl}} P E^4 = 18$. -/
@[simp, grind =] theorem completeConicIntegral_pow_one_four (R : Type*) [CommRing R] :
    completeConicIntegral R (C (tautologicalClass (0 : Fin 6 → R)) * X ^ 4) = 18 := by
  rw [completeConicIntegral_def, blowupIntegral_C_mul_X_pow,
    blowupMonomialIntegral_of_le _ _ _ _ _ (by decide : 4 ≠ 0) (by decide : 3 ≤ 4)]
  have hsub : 4 - 3 = 1 := rfl
  have hsub1 : 4 - 1 = 3 := rfl
  rw [hsub, hsub1, segreClass_veroneseNormalChern_one, veronesePullback_tautologicalClass]
  set H := tautologicalClass (0 : Fin 3 → R)
  have hprod : (2 : ℕ) • H * -((9 : ℕ) • H) = -((18 : ℕ) • H ^ 2) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hprod, map_neg, relPushforward_fin3_nsmul_sq]
  ring

/-- Top exceptional self-intersection $\int_{\mathrm{Bl}} E^5 = 51$. -/
@[simp, grind =] theorem completeConicIntegral_pow_zero_five (R : Type*) [CommRing R] :
    completeConicIntegral R (X ^ 5) = 51 := by
  rw [completeConicIntegral_def, blowupIntegral_X_pow,
    blowupMonomialIntegral_of_le _ _ _ _ _ (by decide : 5 ≠ 0) (by decide : 3 ≤ 5)]
  have hsub : 5 - 3 = 2 := rfl
  have hsub1 : 5 - 1 = 4 := rfl
  rw [hsub, hsub1, map_one, one_mul, segreClass_veroneseNormalChern_two,
    relPushforward_fin3_nsmul_sq]
  ring

/-- First characteristic number of complete conics: $\int_{\mathrm{Bl}} p^5 = 1$ (one conic through
five general points). -/
@[simp, grind =] theorem completeConicIntegral_char_five_zero (R : Type*) [CommRing R] :
    completeConicIntegral R (conicPointClass R ^ 5) = 1 := by
  rw [conicPointClass_def, completeConicIntegral_pow_five_zero]

/-- Second characteristic number of complete conics: $\int_{\mathrm{Bl}} p^4 l = 2$. -/
@[simp, grind =] theorem completeConicIntegral_char_four_one (R : Type*) [CommRing R] :
    completeConicIntegral R (conicPointClass R ^ 4 * conicLineClass R) = 2 := by
  set P := tautologicalClass (0 : Fin 6 → R)
  have hexp : conicPointClass R ^ 4 * conicLineClass R =
      2 • C P ^ 5 - C P ^ 4 * X := by
    rw [conicPointClass_def, conicLineClass_def]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  rw [hexp, map_sub, map_nsmul, completeConicIntegral_pow_five_zero,
    completeConicIntegral_pow_four_one]
  norm_num

/-- Third characteristic number of complete conics: $\int_{\mathrm{Bl}} p^3 l^2 = 4$. -/
@[simp, grind =] theorem completeConicIntegral_char_three_two (R : Type*) [CommRing R] :
    completeConicIntegral R (conicPointClass R ^ 3 * conicLineClass R ^ 2) = 4 := by
  set P := tautologicalClass (0 : Fin 6 → R)
  have hexp : conicPointClass R ^ 3 * conicLineClass R ^ 2 =
      4 • C P ^ 5 - 4 • (C P ^ 4 * X) + C P ^ 3 * X ^ 2 := by
    rw [conicPointClass_def, conicLineClass_def]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  rw [hexp, map_add, map_sub, map_nsmul, map_nsmul, completeConicIntegral_pow_five_zero,
    completeConicIntegral_pow_four_one, completeConicIntegral_pow_three_two]
  norm_num

/-- Fourth characteristic number of complete conics: $\int_{\mathrm{Bl}} p^2 l^3 = 4$. -/
@[simp, grind =] theorem completeConicIntegral_char_two_three (R : Type*) [CommRing R] :
    completeConicIntegral R (conicPointClass R ^ 2 * conicLineClass R ^ 3) = 4 := by
  set P := tautologicalClass (0 : Fin 6 → R)
  have hexp : conicPointClass R ^ 2 * conicLineClass R ^ 3 =
      8 • C P ^ 5 - 12 • (C P ^ 4 * X) + 6 • (C P ^ 3 * X ^ 2) - C P ^ 2 * X ^ 3 := by
    rw [conicPointClass_def, conicLineClass_def]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  rw [hexp, map_sub, map_add, map_sub, map_nsmul, map_nsmul, map_nsmul,
    completeConicIntegral_pow_five_zero, completeConicIntegral_pow_four_one,
    completeConicIntegral_pow_three_two, completeConicIntegral_pow_two_three]
  norm_num

/-- Fifth characteristic number of complete conics: $\int_{\mathrm{Bl}} p l^4 = 2$. -/
@[simp, grind =] theorem completeConicIntegral_char_one_four (R : Type*) [CommRing R] :
    completeConicIntegral R (conicPointClass R * conicLineClass R ^ 4) = 2 := by
  set P := tautologicalClass (0 : Fin 6 → R)
  have hexp : conicPointClass R * conicLineClass R ^ 4 =
      16 • C P ^ 5 - 32 • (C P ^ 4 * X) + 24 • (C P ^ 3 * X ^ 2) -
        8 • (C P ^ 2 * X ^ 3) + C P * X ^ 4 := by
    rw [conicPointClass_def, conicLineClass_def]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  rw [hexp, map_add, map_sub, map_add, map_sub, map_nsmul, map_nsmul, map_nsmul, map_nsmul,
    completeConicIntegral_pow_five_zero, completeConicIntegral_pow_four_one,
    completeConicIntegral_pow_three_two, completeConicIntegral_pow_two_three,
    completeConicIntegral_pow_one_four]
  norm_num

/-- Sixth characteristic number of complete conics: $\int_{\mathrm{Bl}} l^5 = 1$ (one conic tangent
to five general lines). -/
@[simp, grind =] theorem completeConicIntegral_char_zero_five (R : Type*) [CommRing R] :
    completeConicIntegral R (conicLineClass R ^ 5) = 1 := by
  set P := tautologicalClass (0 : Fin 6 → R)
  have hexp : conicLineClass R ^ 5 =
      32 • C P ^ 5 - 80 • (C P ^ 4 * X) + 80 • (C P ^ 3 * X ^ 2) -
        40 • (C P ^ 2 * X ^ 3) + 10 • (C P * X ^ 4) - X ^ 5 := by
    rw [conicLineClass_def]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  rw [hexp, map_sub, map_add, map_sub, map_add, map_sub, map_nsmul, map_nsmul, map_nsmul,
    map_nsmul, map_nsmul, completeConicIntegral_pow_five_zero,
    completeConicIntegral_pow_four_one, completeConicIntegral_pow_three_two,
    completeConicIntegral_pow_two_three, completeConicIntegral_pow_one_four,
    completeConicIntegral_pow_zero_five]
  norm_num

/-- Projective duality symmetry $\int_{\mathrm{Bl}} p^{5 - k} l^k =
\int_{\mathrm{Bl}} p^k l^{5 - k}$ across all six characteristic numbers ($k \le 5$). -/
theorem completeConicIntegral_point_line_duality (R : Type*) [CommRing R] {k : ℕ} (hk : k ≤ 5) :
    completeConicIntegral R (conicPointClass R ^ (5 - k) * conicLineClass R ^ k) =
      completeConicIntegral R (conicPointClass R ^ k * conicLineClass R ^ (5 - k)) := by
  interval_cases k <;> simp

/-- Decomposition $t = 2(p + l)$ of the conic-tangency divisor class in terms of the point-incidence
and line-tangency classes in $A[E]$. -/
theorem conicTangencyClass_eq_two_smul_add (R : Type*) [CommRing R] :
    conicTangencyClass R = 2 • (conicPointClass R + conicLineClass R) := by
  rw [conicTangencyClass_def, conicPointClass_def, conicLineClass_def]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]
  ring

/-- Steiner's naive Bézout intersection count $\int_{\mathrm{Bl}} (6 p)^5 = 7776$ in $\mathbb{P}^5$
prior to blowing up the Veronese surface of double lines. -/
theorem completeConicIntegral_six_smul_point_pow_five (R : Type*) [CommRing R] :
    completeConicIntegral R ((6 • conicPointClass R) ^ 5) = 7776 := by
  rw [smul_pow, map_nsmul, completeConicIntegral_char_five_zero]
  norm_num

/-- **Chasles–Steiner five-conic theorem**: over any commutative ring $R$, the excess-corrected
intersection number $\int_{\mathrm{Bl}} t^5$ of five conic-tangency divisors on the complete conic
variety equals $3264$. -/
@[simp, grind =] theorem completeConicIntegral_conicTangencyClass_pow_five
    (R : Type*) [CommRing R] :
    completeConicIntegral R (conicTangencyClass R ^ 5) = 3264 := by
  set p := conicPointClass R
  set l := conicLineClass R
  have hexp : conicTangencyClass R ^ 5 =
      32 • p ^ 5 + 160 • (p ^ 4 * l) + 320 • (p ^ 3 * l ^ 2) +
        320 • (p ^ 2 * l ^ 3) + 160 • (p * l ^ 4) + 32 • l ^ 5 := by
    rw [conicTangencyClass_eq_two_smul_add]
    change (2 • (p + l)) ^ 5 = _
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hexp]
  simp only [map_add, map_nsmul, p, l, completeConicIntegral_char_five_zero,
    completeConicIntegral_char_four_one, completeConicIntegral_char_three_two,
    completeConicIntegral_char_two_three, completeConicIntegral_char_one_four,
    completeConicIntegral_char_zero_five]
  norm_num

end CompleteConics

end AlgebraicGeometry.ProjectiveBundle
