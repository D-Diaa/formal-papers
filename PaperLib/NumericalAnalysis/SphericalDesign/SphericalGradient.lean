module

public import PaperLib.Analysis.BrouwerDegree.AcuteAngle
public import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Multivariate
public import PaperLib.NumericalAnalysis.SphericalDesign.AreaRegularPartition
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Spherical Gradient, $L^1$-Gradient Norm Ball, and Topological Design Criterion

Differential calculus of polynomials on $S^d \subseteq \mathbb{R}^{d+1}$, geometry of the open
unit ball $\Omega$ of the $L^1$-spherical-gradient norm on zero-mean spherical polynomials
$\mathcal{P}_t(S^d)$, the acute-angle Brouwer existence criterion for spherical $t$-designs, and
concatenation and nesting of spherical designs.

## Main declarations

- `Quadrature.IsSphericalDesign.append`, `Quadrature.radialExtension`, `Quadrature.sphericalGrad`,
  `Quadrature.sphericalGrad_sphereEval`, `Quadrature.inner_sphericalGrad_self`,
  `Quadrature.continuous_sphericalGrad_of_mem`,
  `Quadrature.exists_mvPolynomial_sphericalGrad_coord`,
  `Quadrature.hasDerivWithinAt_eval_sphere_curve`,
  `Quadrature.abs_sub_le_sphericalDist_mul_of_norm_sphericalGrad_le`.
- `Quadrature.sphericalGradL1Norm`, `Quadrature.eq_zero_of_sphericalGradL1Norm_eq_zero`,
  `Quadrature.sphericalGradUnitBall`, `Quadrature.isOpen_sphericalGradUnitBall`,
  `Quadrature.isBounded_sphericalGradUnitBall`,
  `Quadrature.isBounded_image_equivLp_sphericalGradUnitBall`,
  `Quadrature.not_isBounded_sphericalGradUnitBall_zero`,
  `Quadrature.mem_frontier_sphericalGradUnitBall_iff`,
  `Quadrature.nonempty_frontier_sphericalGradUnitBall`,
  `Quadrature.isCompact_frontier_sphericalGradUnitBall`.
- `Quadrature.exists_isSphericalDesign_of_continuous_sum_pos_on_frontier`,
  `Quadrature.NestedSphericalDesignConjecture`.
-/

public section
noncomputable section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped Gradient RealInnerProductSpace Topology

namespace Quadrature

/-! ### 1. Concatenation of Spherical Designs -/

/-- Appending an $N$-point spherical $t$-design and an $M$-point spherical $t$-design yields an
$(N + M)$-point spherical $t$-design on $S^d$. -/
theorem IsSphericalDesign.append {d t N M : ℕ} {x : Fin N → UnitSphere d}
    {y : Fin M → UnitSphere d} (hx : IsSphericalDesign d t x) (hy : IsSphericalDesign d t y) :
    IsSphericalDesign d t (Fin.append x y) := by
  rw [isSphericalDesign_iff] at hx hy ⊢
  obtain ⟨hN, hx_eq⟩ := hx; obtain ⟨hM, hy_eq⟩ := hy
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNM_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hN) (Nat.cast_nonneg M)
  refine ⟨by omega, fun P hP ↦ ?_⟩
  set I : ℝ := ∫ u, sphereEval P u ∂(sphereProbMeasure d)
  have hsum_x : ∑ i : Fin N, sphereEval P (x i) = (N : ℝ) * I := by
    rw [show I = _ from hx_eq P hP, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
  have hsum_y : ∑ j : Fin M, sphereEval P (y j) = (M : ℝ) * I := by
    rw [show I = _ from hy_eq P hP, ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hsum_x, hsum_y, Nat.cast_add]
  rw [show (N : ℝ) * I + (M : ℝ) * I = ((N : ℝ) + (M : ℝ)) * I by ring,
    ← mul_assoc, inv_mul_cancel₀ hNM_pos.ne', one_mul]

/-! ### 2. Radial Extension and Spherical Gradient -/

/-- Zero-homogeneous radial extension $y \mapsto f(y / \|y\|)$ on
$\mathbb{R}^{d+1} \setminus \{0\}$ (taking value $0$ at the origin). -/
def radialExtension {d : ℕ} (f : UnitSphere d → ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  if hy : y = 0 then 0
  else f ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hy)⟩

theorem radialExtension_def {d : ℕ} (f : UnitSphere d → ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    radialExtension f y = if hy : y = 0 then 0
      else f ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hy)⟩ := by rfl

@[simp, grind =]
theorem radialExtension_zero {d : ℕ} (f : UnitSphere d → ℝ) : radialExtension f 0 = 0 := by
  simp [radialExtension_def]

/-- Evaluation of `Quadrature.radialExtension` away from the origin. -/
theorem radialExtension_of_ne_zero {d : ℕ} (f : UnitSphere d → ℝ)
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : y ≠ 0) :
    radialExtension f y =
      f ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hy)⟩ := by
  simp [radialExtension_def, hy]

/-- Positive zero-homogeneity of `Quadrature.radialExtension` along rays from the origin. -/
theorem radialExtension_smul_pos {d : ℕ} (f : UnitSphere d → ℝ) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    radialExtension f (r • y) = radialExtension f y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
    rw [radialExtension_of_ne_zero f hry, radialExtension_of_ne_zero f hy]
    congr 1; apply Subtype.ext; change ‖r • y‖⁻¹ • (r • y) = ‖y‖⁻¹ • y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv, smul_smul,
      show r⁻¹ * ‖y‖⁻¹ * r = ‖y‖⁻¹ by field_simp [hr.ne']]

@[simp, grind =]
theorem radialExtension_coe {d : ℕ} (f : UnitSphere d → ℝ) (x : UnitSphere d) :
    radialExtension f (x : EuclideanSpace ℝ (Fin (d + 1))) = f x := by
  have hx_norm : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx_ne : (x : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun h ↦ by simp [h] at hx_norm
  simp [radialExtension_def, hx_ne, hx_norm]

/-- **Spherical Gradient**: the tangential gradient of $f : S^d \to \mathbb{R}$ at $x \in S^d$,
defined as the Euclidean Hilbert gradient of `radialExtension f` evaluated at $x$. -/
def sphericalGrad {d : ℕ} (f : UnitSphere d → ℝ) (x : UnitSphere d) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  gradient (radialExtension f) (x : EuclideanSpace ℝ (Fin (d + 1)))

theorem sphericalGrad_def {d : ℕ} (f : UnitSphere d → ℝ) (x : UnitSphere d) :
    sphericalGrad f x = gradient (radialExtension f) (x : EuclideanSpace ℝ (Fin (d + 1))) := by
  rfl

private lemma hasFDerivAt_radialExtension_sphereEval {d : ℕ}
    (P : MvPolynomial (Fin (d + 1)) ℝ) (x : UnitSphere d) :
    HasFDerivAt (radialExtension (sphereEval P))
      ((innerSL ℝ (P.euclideanGrad x.1 - ⟪x.1, P.euclideanGrad x.1⟫ • x.1)) :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) x.1 := by
  set x₀ : EuclideanSpace ℝ (Fin (d + 1)) := x.1
  have hx_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx_norm
  have hev : radialExtension (sphereEval P) =ᶠ[𝓝 x₀]
      fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ eval (fun i ↦ (‖y‖⁻¹ • y) i) P := by
    filter_upwards [isOpen_ne.mem_nhds hx_ne] with y hy
    simp [radialExtension_def, hy, sphereEval_apply]
  have hd_norm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖y‖)
      (innerSL ℝ x₀) x₀ := by
    have hsq := ((hasFDerivAt_id x₀).norm_sq).sqrt (by dsimp only [id]; rw [hx_norm]; norm_num)
    dsimp only [id] at hsq
    rw [show (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y), hx_norm] at hsq
    exact hsq.congr_fderiv (by ext v; simp only [one_pow, Real.sqrt_one, mul_one,
      ContinuousLinearMap.comp_id, smul_apply, coe_innerSL_apply, nsmul_eq_mul, smul_eq_mul]; ring)
  have hd_inv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖y‖⁻¹)
      (-(innerSL ℝ x₀)) x₀ := by
    have h := HasFDerivAt.comp x₀ (hasFDerivAt_inv (by rw [hx_norm]; exact one_ne_zero)) hd_norm
    rw [hx_norm] at h; exact h.congr_fderiv (by ext v; simp)
  have hd_proj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖y‖⁻¹ • y)
      (ContinuousLinearMap.id ℝ _ - (innerSL ℝ x₀).smulRight x₀) x₀ :=
    (hd_inv.smul (hasFDerivAt_id x₀)).congr_fderiv (by ext1 v; simp [hx_norm, sub_eq_add_neg])
  have hx_fix : ‖x₀‖⁻¹ • x₀ = x₀ := by simp [hx_norm]
  have hd_eval : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ eval (fun i ↦ z i) P)
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ eval (fun i ↦ z i) P) (‖x₀‖⁻¹ • x₀))
      (‖x₀‖⁻¹ • x₀) :=
    (((P.hasFDerivAt_eval (EuclideanSpace.equiv (Fin (d + 1)) ℝ (‖x₀‖⁻¹ • x₀))).comp
      (‖x₀‖⁻¹ • x₀)
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).hasFDerivAt).differentiableAt).hasFDerivAt
  have hd_comp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ eval (fun i ↦ (‖y‖⁻¹ • y) i) P)
      ((fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ eval (fun i ↦ z i) P) x₀).comp
        (ContinuousLinearMap.id ℝ _ - (innerSL ℝ x₀).smulRight x₀)) x₀ := by
    have h := HasFDerivAt.comp x₀ hd_eval hd_proj
      (f := fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖y‖⁻¹ • y)
      (g := fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ eval (fun i ↦ z i) P)
    rwa [hx_fix] at h
  refine (hd_comp.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, ← inner_euclideanGrad_eq_fderiv,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x₀ _]; ring

/-- Tangential projection formula $\nabla(\mathrm{sphereEval}\,P)(x) = \nabla_{\mathrm{eucl}} P(x)
- \langle x, \nabla_{\mathrm{eucl}} P(x) \rangle_{\mathbb{R}} x$. -/
theorem sphericalGrad_sphereEval {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ) (x : UnitSphere d) :
    sphericalGrad (sphereEval P) x = P.euclideanGrad (x : EuclideanSpace ℝ (Fin (d + 1))) -
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        P.euclideanGrad (x : EuclideanSpace ℝ (Fin (d + 1)))⟫ •
        (x : EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [sphericalGrad_def]; apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, (hasFDerivAt_radialExtension_sphereEval P x).fderiv, coe_innerSL_apply]

theorem sphericalGrad_add_of_mem {d t : ℕ} {P Q : C(UnitSphere d, ℝ)}
    (hP : P ∈ unitSpherePolySubmodule d t) (hQ : Q ∈ unitSpherePolySubmodule d t)
    (x : UnitSphere d) :
    sphericalGrad (⇑P + ⇑Q) x = sphericalGrad P x + sphericalGrad Q x := by
  obtain ⟨P₀, _, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hP
  obtain ⟨Q₀, _, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hQ
  have hcoe : (⇑(sphereEval P₀) + ⇑(sphereEval Q₀) : UnitSphere d → ℝ) =
      sphereEval (P₀ + Q₀) := by ext y; simp
  rw [hcoe, sphericalGrad_sphereEval, sphericalGrad_sphereEval, sphericalGrad_sphereEval,
    euclideanGrad_add, inner_add_right, add_smul]; abel

theorem sphericalGrad_smul_of_mem {d t : ℕ} (c : ℝ) {P : C(UnitSphere d, ℝ)}
    (hP : P ∈ unitSpherePolySubmodule d t) (x : UnitSphere d) :
    sphericalGrad (c • ⇑P) x = c • sphericalGrad P x := by
  obtain ⟨P₀, _, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hP
  have hcoe : (c • ⇑(sphereEval P₀) : UnitSphere d → ℝ) = sphereEval (c • P₀) := by ext y; simp
  rw [hcoe, sphericalGrad_sphereEval, sphericalGrad_sphereEval, euclideanGrad_smul,
    real_inner_smul_right, smul_sub, mul_smul]

/-- Tangentiality $\langle x, \nabla(\mathrm{sphereEval}\,P)(x) \rangle_{\mathbb{R}} = 0$. -/
theorem inner_sphericalGrad_sphereEval_self {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ)
    (x : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), sphericalGrad (sphereEval P) x⟫ = 0 := by
  have hx_norm : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [sphericalGrad_sphereEval, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx_norm]; ring

/-- Tangentiality $\langle x, \nabla P(x) \rangle_{\mathbb{R}} = 0$ for every
$P \in \mathrm{Pol}_t(S^d)$ and $x \in S^d$. -/
theorem inner_sphericalGrad_self {d t : ℕ} {P : C(UnitSphere d, ℝ)}
    (hP : P ∈ unitSpherePolySubmodule d t) (x : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), sphericalGrad P x⟫ = 0 := by
  obtain ⟨Q, _, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hP
  exact inner_sphericalGrad_sphereEval_self Q x

/-- Continuity of $\nabla P : S^d \to \mathbb{R}^{d+1}$ for $P \in \mathrm{Pol}_t(S^d)$. -/
theorem continuous_sphericalGrad_of_mem {d t : ℕ} {P : C(UnitSphere d, ℝ)}
    (hP : P ∈ unitSpherePolySubmodule d t) : Continuous (sphericalGrad P) := by
  obtain ⟨Q, _, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hP
  have heq : sphericalGrad (sphereEval Q) = fun x : UnitSphere d ↦
      Q.euclideanGrad x.1 - ⟪x.1, Q.euclideanGrad x.1⟫ • x.1 := funext (sphericalGrad_sphereEval Q)
  rw [heq]
  have hgrad_cont : Continuous (fun x : UnitSphere d ↦ Q.euclideanGrad x.1) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hpi : (fun x : UnitSphere d ↦ eval (fun k ↦ x.1 k) (pderiv i Q)) =
        fun x ↦ sphereEval (pderiv i Q) x := funext fun x ↦ (sphereEval_apply _ x).symm
    change Continuous (fun x : UnitSphere d ↦ eval (fun k ↦ x.1 k) (pderiv i Q))
    rw [hpi]; exact (sphereEval (pderiv i Q)).continuous
  exact hgrad_cont.sub
    ((continuous_subtype_val.inner (𝕜 := ℝ) hgrad_cont).smul continuous_subtype_val)

private lemma totalDegree_pderiv_le_sub_one {d : ℕ} (k : Fin (d + 1))
    (P : MvPolynomial (Fin (d + 1)) ℝ) : (pderiv k P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  have hm' : m + Finsupp.single k 1 ∈ P.support :=
    mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hm) (by simp [coeff_pderiv, h0])
  have hle := le_totalDegree hm'
  have hsum : (m + Finsupp.single k 1).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

/-- **Degree-$(t + 1)$ Coordinate Representation of the Spherical Gradient**: for any
$P \in \mathrm{Pol}_t(S^d)$ and coordinate $i$, $(\nabla P)_i$ on $S^d$ agrees with the
restriction of a polynomial $Q$ of total degree at most $t + 1$. -/
theorem exists_mvPolynomial_sphericalGrad_coord {d t : ℕ} {P : C(UnitSphere d, ℝ)}
    (hP : P ∈ unitSpherePolySubmodule d t) (i : Fin (d + 1)) :
    ∃ Q : MvPolynomial (Fin (d + 1)) ℝ, Q.totalDegree ≤ t + 1 ∧
      ∀ x : UnitSphere d, sphericalGrad P x i = sphereEval Q x := by
  obtain ⟨P₀, hP₀_deg, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hP
  let Q : MvPolynomial (Fin (d + 1)) ℝ :=
    pderiv i P₀ + C (-1 : ℝ) * (X i * ∑ k : Fin (d + 1), X k * pderiv k P₀)
  have hpderiv_deg : ∀ k : Fin (d + 1), (pderiv k P₀).totalDegree ≤ t :=
    fun k ↦ (totalDegree_pderiv_le_sub_one k P₀).trans ((Nat.sub_le _ 1).trans hP₀_deg)
  have hterm_deg : ∀ k : Fin (d + 1), (X k * pderiv k P₀).totalDegree ≤ t := fun k ↦ by
    by_cases hk0 : pderiv k P₀ = 0
    · simp [hk0]
    · refine (totalDegree_mul (X k) (pderiv k P₀)).trans ?_; rw [totalDegree_X]
      have hdeg_k := (totalDegree_pderiv_le_sub_one k P₀).trans (Nat.sub_le_sub_right hP₀_deg 1)
      have ht_pos : 1 ≤ t := by
        by_contra ht0; have hP₀0 : P₀.totalDegree = 0 := by omega
        rw [totalDegree_eq_zero_iff_eq_C.mp hP₀0, pderiv_C] at hk0; exact hk0 rfl
      omega
  have hsum_deg : (∑ k : Fin (d + 1), X k * pderiv k P₀).totalDegree ≤ t := by
    suffices ∀ s : Finset (Fin (d + 1)), (∑ k ∈ s, X k * pderiv k P₀).totalDegree ≤ t from
      this univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [sum_insert hk]; exact (totalDegree_add _ _).trans (max_le (hterm_deg k) ih)
  have hQ_deg : Q.totalDegree ≤ t + 1 := by
    refine (totalDegree_add _ _).trans (max_le ((hpderiv_deg i).trans (Nat.le_succ t)) ?_)
    refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
    refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_X]; omega
  refine ⟨Q, hQ_deg, fun x ↦ ?_⟩
  rw [sphericalGrad_sphereEval, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
  have hgrad_coord : ∀ k : Fin (d + 1),
      (P₀.euclideanGrad (x : EuclideanSpace ℝ (Fin (d + 1)))) k =
        eval (fun j ↦ x.1 j) (pderiv k P₀) := fun _ ↦ rfl
  simp only [Q, map_add, map_mul, map_sum, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.sum_apply, sphereEval_apply, eval_C, eval_X, hgrad_coord, RCLike.inner_apply,
    conj_trivial]
  rw [show (∑ k : Fin (d + 1), eval (fun j ↦ x.1 j) (pderiv k P₀) * x.1 k) =
    ∑ k : Fin (d + 1), x.1 k * eval (fun j ↦ x.1 j) (pderiv k P₀) from
    sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

/-- **Spherical Curve Chain Rule**: if $P \in \mathrm{Pol}_t(S^d)$ and $w : \mathbb{R} \to S^d$
has derivative $v \in \mathbb{R}^{d+1}$ within $S$ at $s$, then $\tau \mapsto P(w(\tau))$ has
derivative $\langle \nabla P(w(s)), v \rangle_{\mathbb{R}}$ within $S$ at $s$. -/
theorem hasDerivWithinAt_eval_sphere_curve {d t : ℕ} (P : C(UnitSphere d, ℝ))
    (hP : P ∈ unitSpherePolySubmodule d t) {w : ℝ → UnitSphere d}
    {v : EuclideanSpace ℝ (Fin (d + 1))} {S : Set ℝ} {s : ℝ}
    (hw : HasDerivWithinAt (fun τ ↦ (w τ : EuclideanSpace ℝ (Fin (d + 1)))) v S s) :
    HasDerivWithinAt (fun τ ↦ P (w τ)) ⟪sphericalGrad P (w s), v⟫ S s := by
  obtain ⟨Q, _, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hP
  have hcomp := (hasFDerivAt_radialExtension_sphereEval Q (w s)).comp_hasDerivWithinAt s hw
  have heq : (radialExtension (sphereEval Q) ∘
      fun τ ↦ (w τ : EuclideanSpace ℝ (Fin (d + 1)))) = fun τ ↦ sphereEval Q (w τ) := by
    ext τ; simp
  rw [heq] at hcomp
  exact hcomp.congr_deriv (by rw [coe_innerSL_apply, ← sphericalGrad_sphereEval])

private lemma exists_geodesic_unit_perp {d : ℕ} (hd : 1 ≤ d) (x y : UnitSphere d) :
    ∃ v : EuclideanSpace ℝ (Fin (d + 1)), ‖v‖ = 1 ∧ ⟪x.1, v⟫ = 0 ∧
      y.1 = Real.cos (sphericalDist x y) • x.1 + Real.sin (sphericalDist x y) • v := by
  set θ := sphericalDist x y
  have hx_n : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy_n : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hcos : ⟪x.1, y.1⟫ = Real.cos θ := by
    dsimp only [θ]; rw [sphericalDist_eq_angle]
    exact InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hx_n hy_n
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sphericalDist_nonneg x y) (sphericalDist_le_pi x y)
  let w : EuclideanSpace ℝ (Fin (d + 1)) := y.1 - Real.cos θ • x.1
  have horth_w : ⟪x.1, w⟫ = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, hcos, hx_n]
  have hnorm_w_sq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hx_n, hy_n,
      mul_one, sq_abs, real_inner_comm x.1 y.1, hcos]
    linear_combination -Real.sin_sq_add_cos_sq θ
  have hnorm_w : ‖w‖ = Real.sin θ := by nlinarith [norm_nonneg w]
  by_cases hw : w = 0
  · have hsin0 : Real.sin θ = 0 := by rw [← hnorm_w, hw, norm_zero]
    have hy_cos : y.1 = Real.cos θ • x.1 := sub_eq_zero.mp hw
    let i₀ : Fin (d + 1) := ⟨0, by omega⟩; let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    let u : EuclideanSpace ℝ (Fin (d + 1)) :=
      x.1 i₁ • EuclideanSpace.single i₀ 1 - x.1 i₀ • EuclideanSpace.single i₁ 1
    by_cases hu : u = 0
    · have hx0 : x.1 i₀ = 0 := by
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z i₁) hu
        have hne : i₀ ≠ i₁ := fun he ↦ absurd (congrArg Fin.val he) (by simp [i₀, i₁])
        simpa [u, hne] using h1
      exact ⟨EuclideanSpace.single i₀ 1, by simp, by rw [PiLp.inner_apply]; simp [hx0],
        by simp [hy_cos, hsin0]⟩
    · refine ⟨‖u‖⁻¹ • u, norm_smul_inv_norm hu, ?_, by simp [hy_cos, hsin0]⟩
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have h0 : ⟪x.1, EuclideanSpace.single i₀ (1 : ℝ)⟫ = x.1 i₀ := by simp [PiLp.inner_apply]
      have h1 : ⟪x.1, EuclideanSpace.single i₁ (1 : ℝ)⟫ = x.1 i₁ := by simp [PiLp.inner_apply]
      rw [h0, h1]; ring
  · refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw, by simp [real_inner_smul_right, horth_w], ?_⟩
    rw [← hnorm_w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
    dsimp only [w]; abel

/-- **Spherical Geodesic Lipschitz Bound**: for $d \ge 1$ and $P \in \mathrm{Pol}_t(S^d)$, if
$\|\nabla P(z)\| \le B$ whenever $\rho(x, z) \le \rho(x, y)$, then
$|P(x) - P(y)| \le \rho(x, y) B$. -/
theorem abs_sub_le_sphericalDist_mul_of_norm_sphericalGrad_le {d t : ℕ} (hd : 1 ≤ d)
    {P : C(UnitSphere d, ℝ)} (hP : P ∈ unitSpherePolySubmodule d t) (x y : UnitSphere d) {B : ℝ}
    (hle : ∀ z : UnitSphere d, sphericalDist x z ≤ sphericalDist x y → ‖sphericalGrad P z‖ ≤ B) :
    |P x - P y| ≤ sphericalDist x y * B := by
  obtain ⟨v, hv_norm, hv_orth, hy_eq⟩ := exists_geodesic_unit_perp hd x y
  set θ := sphericalDist x y
  have hθ0 : 0 ≤ θ := sphericalDist_nonneg x y
  have hθ_pi : θ ≤ Real.pi := sphericalDist_le_pi x y
  have hx_n : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  let γ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun τ ↦ Real.cos τ • x.1 + Real.sin τ • v
  let γ' : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun τ ↦ (-Real.sin τ) • x.1 + Real.cos τ • v
  have hγ_norm : ∀ τ : ℝ, ‖γ τ‖ = 1 := fun τ ↦ by
    have hsq : ‖γ τ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx_n,
        hv_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        hv_orth, mul_zero, mul_zero]
      linear_combination Real.cos_sq_add_sin_sq τ
    nlinarith [norm_nonneg (γ τ)]
  have hγ'_norm : ∀ τ : ℝ, ‖γ' τ‖ = 1 := fun τ ↦ by
    have hsq : ‖γ' τ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx_n,
        hv_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        hv_orth, mul_zero, mul_zero]
      linear_combination Real.sin_sq_add_cos_sq τ
    nlinarith [norm_nonneg (γ' τ)]
  let γ_sp : ℝ → UnitSphere d := fun τ ↦ ⟨γ τ, mem_sphere_zero_iff_norm.mpr (hγ_norm τ)⟩
  have hγ_dist : ∀ τ ∈ Icc 0 θ, sphericalDist x (γ_sp τ) ≤ θ := fun τ hτ ↦ by
    have hcos_τ : ⟪x.1, (γ_sp τ).1⟫ = Real.cos τ := by
      simp [γ_sp, γ, inner_add_right, real_inner_smul_right, hx_n, hv_orth]
    rw [sphericalDist_eq_angle, InnerProductGeometry.angle, hx_n,
      mem_sphere_zero_iff_norm.mp (γ_sp τ).2, mul_one, div_one, hcos_τ,
      Real.arccos_cos hτ.1 (hτ.2.trans hθ_pi)]; exact hτ.2
  have hg_deriv : ∀ τ ∈ Icc 0 θ,
      HasDerivWithinAt (fun s ↦ P (γ_sp s)) ⟪sphericalGrad P (γ_sp τ), γ' τ⟫ (Icc 0 θ) τ :=
    fun τ _ ↦ hasDerivWithinAt_eval_sphere_curve P hP
      ((((Real.hasDerivAt_cos τ).smul_const x.1).add
        ((Real.hasDerivAt_sin τ).smul_const v)).hasDerivWithinAt)
  have hg_bound : ∀ τ ∈ Icc 0 θ, ‖⟪sphericalGrad P (γ_sp τ), γ' τ⟫‖ ≤ B := fun τ hτ ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [hγ'_norm τ, mul_one]; exact hle (γ_sp τ) (hγ_dist τ hτ))
  have hmv := (convex_Icc (0 : ℝ) θ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_bound ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩
  have h0_eq : γ_sp 0 = x := Subtype.ext (by simp [γ_sp, γ])
  have hθ_eq : γ_sp θ = y := Subtype.ext (by simpa [γ_sp, γ] using hy_eq.symm)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hθ0, hθ_eq, h0_eq,
    abs_sub_comm] at hmv; linarith

/-! ### 3. $L^1$-Spherical-Gradient Norm and Open Unit Ball $\Omega$ -/

/-- The $L^1$-spherical-gradient seminorm $\|P\|_\nabla = \int_{S^d} \|\nabla P(x)\|\,d\mu_d(x)$
on `zeroMeanSpherePoly d t`. -/
def sphericalGradL1Norm (d t : ℕ) (P : zeroMeanSpherePoly d t) : ℝ :=
  ∫ x, ‖sphericalGrad P.1 x‖ ∂(sphereProbMeasure d)

theorem sphericalGradL1Norm_def (d t : ℕ) (P : zeroMeanSpherePoly d t) :
    sphericalGradL1Norm d t P = ∫ x, ‖sphericalGrad P.1 x‖ ∂(sphereProbMeasure d) := by rfl

@[simp]
theorem sphericalGradL1Norm_zero (d t : ℕ) : sphericalGradL1Norm d t 0 = 0 := by
  rw [sphericalGradL1Norm_def]
  have h0 : ((0 : zeroMeanSpherePoly d t).1 : UnitSphere d → ℝ) =
      sphereEval (0 : MvPolynomial (Fin (d + 1)) ℝ) := by ext x; simp
  rw [h0, show (fun x : UnitSphere d ↦
    ‖sphericalGrad (sphereEval (0 : MvPolynomial (Fin (d + 1)) ℝ)) x‖) = fun _ ↦ 0 by
    ext x; rw [sphericalGrad_sphereEval]; simp, integral_zero]

/-- Nonnegativity of `Quadrature.sphericalGradL1Norm`. -/
theorem sphericalGradL1Norm_nonneg (d t : ℕ) (P : zeroMeanSpherePoly d t) :
    0 ≤ sphericalGradL1Norm d t P := by
  rw [sphericalGradL1Norm_def]; exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Absolute homogeneity of `Quadrature.sphericalGradL1Norm` under real scalar multiplication. -/
theorem sphericalGradL1Norm_smul (d t : ℕ) (c : ℝ) (P : zeroMeanSpherePoly d t) :
    sphericalGradL1Norm d t (c • P) = |c| * sphericalGradL1Norm d t P := by
  have hP_poly : P.1 ∈ unitSpherePolySubmodule d t := (mem_zeroMeanSpherePoly_iff.mp P.2).1
  rw [sphericalGradL1Norm_def, sphericalGradL1Norm_def]
  have hpt : (fun x : UnitSphere d ↦ ‖sphericalGrad (c • P).1 x‖) =
      fun x ↦ |c| * ‖sphericalGrad P.1 x‖ := by
    ext x; change ‖sphericalGrad (c • ⇑P.1) x‖ = _
    rw [sphericalGrad_smul_of_mem c hP_poly x, norm_smul, Real.norm_eq_abs]
  rw [hpt, integral_const_mul]

/-- Subadditivity of `Quadrature.sphericalGradL1Norm` on `zeroMeanSpherePoly d t`. -/
theorem sphericalGradL1Norm_add_le (d t : ℕ) (P₁ P₂ : zeroMeanSpherePoly d t) :
    sphericalGradL1Norm d t (P₁ + P₂) ≤
      sphericalGradL1Norm d t P₁ + sphericalGradL1Norm d t P₂ := by
  have h₁ : P₁.1 ∈ unitSpherePolySubmodule d t := (mem_zeroMeanSpherePoly_iff.mp P₁.2).1
  have h₂ : P₂.1 ∈ unitSpherePolySubmodule d t := (mem_zeroMeanSpherePoly_iff.mp P₂.2).1
  have h₁₂ : (P₁ + P₂).1 ∈ unitSpherePolySubmodule d t :=
    (mem_zeroMeanSpherePoly_iff.mp (P₁ + P₂).2).1
  have hint₁ := (continuous_sphericalGrad_of_mem h₁).norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := sphereProbMeasure d)
  have hint₂ := (continuous_sphericalGrad_of_mem h₂).norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := sphereProbMeasure d)
  have hint₁₂ := (continuous_sphericalGrad_of_mem h₁₂).norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := sphereProbMeasure d)
  rw [sphericalGradL1Norm_def, sphericalGradL1Norm_def, sphericalGradL1Norm_def,
    ← integral_add hint₁ hint₂]
  refine integral_mono hint₁₂ (hint₁.add hint₂) fun x ↦ ?_
  change ‖sphericalGrad (⇑P₁.1 + ⇑P₂.1) x‖ ≤ _
  rw [sphericalGrad_add_of_mem h₁ h₂ x]; exact norm_add_le _ _

/-- Continuity of `Quadrature.sphericalGradL1Norm` on `zeroMeanSpherePoly d t`. -/
theorem continuous_sphericalGradL1Norm (d t : ℕ) : Continuous (sphericalGradL1Norm d t) := by
  let b := Module.finBasis ℝ (zeroMeanSpherePoly d t)
  let cCLM (k : Fin (Module.finrank ℝ (zeroMeanSpherePoly d t))) :
      zeroMeanSpherePoly d t →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
  set M : ℝ := ∑ k, ‖cCLM k‖ * sphericalGradL1Norm d t (b k)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (norm_nonneg _) (sphericalGradL1Norm_nonneg d t (b k))
  refine continuous_iff_continuousAt.mpr fun P₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun P hP ↦ ?_⟩
  have htri1 : sphericalGradL1Norm d t P - sphericalGradL1Norm d t P₀ ≤
      sphericalGradL1Norm d t (P - P₀) := by
    have h := sphericalGradL1Norm_add_le d t (P - P₀) P₀; rw [sub_add_cancel] at h; linarith
  have htri2 : sphericalGradL1Norm d t P₀ - sphericalGradL1Norm d t P ≤
      sphericalGradL1Norm d t (P - P₀) := by
    have h := sphericalGradL1Norm_add_le d t (P₀ - P) P
    have hsm := sphericalGradL1Norm_smul d t (-1) (P - P₀)
    rw [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] at hsm
    rw [sub_add_cancel, hsm] at h; linarith
  have habs_le : |sphericalGradL1Norm d t P - sphericalGradL1Norm d t P₀| ≤
      sphericalGradL1Norm d t (P - P₀) := abs_sub_le_iff.mpr ⟨htri1, htri2⟩
  have hsum_bound : ∀ v : zeroMeanSpherePoly d t, sphericalGradL1Norm d t v ≤ M * ‖v‖ := by
    intro v; conv_lhs => rw [← b.sum_repr v]
    have h_ind : ∀ s : Finset (Fin (Module.finrank ℝ (zeroMeanSpherePoly d t))),
        sphericalGradL1Norm d t (∑ k ∈ s, b.repr v k • b k) ≤
          ∑ k ∈ s, |b.repr v k| * sphericalGradL1Norm d t (b k) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        rw [sum_insert hk, sum_insert hk]
        exact (sphericalGradL1Norm_add_le d t _ _).trans
          (by rw [sphericalGradL1Norm_smul]; linarith)
    refine (h_ind Finset.univ).trans ?_
    rw [show M * ‖v‖ = ∑ k, (‖cCLM k‖ * ‖v‖) * sphericalGradL1Norm d t (b k) by
      dsimp only [M]; rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring]
    refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_
      (sphericalGradL1Norm_nonneg d t (b k))
    change |cCLM k v| ≤ _; rw [← Real.norm_eq_abs]; exact (cCLM k).le_opNorm v
  have hdist : ‖P - P₀‖ < ε / (M + 1) := by rwa [dist_eq_norm] at hP
  have hM1_pos : 0 < M + 1 := by linarith
  rw [Real.dist_eq]
  calc |sphericalGradL1Norm d t P - sphericalGradL1Norm d t P₀|
      ≤ M * ‖P - P₀‖ := habs_le.trans (hsum_bound (P - P₀))
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM_nn
    _ < (M + 1) * (ε / (M + 1)) := by nlinarith [div_pos hε hM1_pos]
    _ = ε := mul_div_cancel₀ ε hM1_pos.ne'

/-- Nondegeneracy of `Quadrature.sphericalGradL1Norm` for $d \ge 1$: if $\|P\|_\nabla = 0$ and
$P \in \mathcal{P}_t(S^d)$, then $P = 0$. -/
theorem eq_zero_of_sphericalGradL1Norm_eq_zero {d t : ℕ} (hd : 1 ≤ d)
    {P : zeroMeanSpherePoly d t} (h0 : sphericalGradL1Norm d t P = 0) : P = 0 := by
  have hP_mem := mem_zeroMeanSpherePoly_iff.mp P.2
  have hcont : Continuous (fun x : UnitSphere d ↦ ‖sphericalGrad P.1 x‖) :=
    (continuous_sphericalGrad_of_mem hP_mem.1).norm
  rw [sphericalGradL1Norm_def] at h0
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h0
  have hgrad0 : ∀ x : UnitSphere d, ‖sphericalGrad P.1 x‖ = 0 :=
    eq_zero_of_continuous_ae_eq_zero hcont hae
  have hconst_pair : ∀ x y : UnitSphere d, P.1 x = P.1 y := fun x y ↦ by
    have hle := abs_sub_le_sphericalDist_mul_of_norm_sphericalGrad_le hd hP_mem.1 x y
      fun z _ ↦ (hgrad0 z).le
    rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at hle
  let x₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hmean0 : ∫ y, P.1 y ∂(sphereProbMeasure d) = 0 := hP_mem.2
  rw [funext fun y ↦ hconst_pair y x₀, integral_const] at hmean0
  simp only [probReal_univ, one_smul] at hmean0
  apply Subtype.ext; ext y; exact (hconst_pair y x₀).trans hmean0

/-- Open unit ball $\Omega = \{P \in \mathcal{P}_t(S^d) : \|P\|_\nabla < 1\}$ of the
$L^1$-spherical-gradient norm. -/
def sphericalGradUnitBall (d t : ℕ) : Set (zeroMeanSpherePoly d t) :=
  {P | sphericalGradL1Norm d t P < 1}

theorem sphericalGradUnitBall_def (d t : ℕ) :
    sphericalGradUnitBall d t = {P | sphericalGradL1Norm d t P < 1} := by rfl

@[simp, grind =]
theorem mem_sphericalGradUnitBall_iff {d t : ℕ} {P : zeroMeanSpherePoly d t} :
    P ∈ sphericalGradUnitBall d t ↔ sphericalGradL1Norm d t P < 1 := by rfl

theorem zero_mem_sphericalGradUnitBall (d t : ℕ) :
    (0 : zeroMeanSpherePoly d t) ∈ sphericalGradUnitBall d t := by simp

/-- Openness of `Quadrature.sphericalGradUnitBall`. -/
theorem isOpen_sphericalGradUnitBall (d t : ℕ) : IsOpen (sphericalGradUnitBall d t) := by
  rw [sphericalGradUnitBall_def]
  exact isOpen_lt (continuous_sphericalGradL1Norm d t) continuous_const

/-- Boundedness of `Quadrature.sphericalGradUnitBall` in `zeroMeanSpherePoly d t` for
$d \ge 1$. -/
theorem isBounded_sphericalGradUnitBall {d t : ℕ} (hd : 1 ≤ d) :
    Bornology.IsBounded (sphericalGradUnitBall d t) := by
  by_cases hsub : Subsingleton (zeroMeanSpherePoly d t)
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, fun P _ ↦ ?_⟩
    rw [hsub.elim P 0, norm_zero]; exact zero_le_one
  have _ : Nontrivial (zeroMeanSpherePoly d t) := not_subsingleton_iff_nontrivial.mp hsub
  have _ : ProperSpace (zeroMeanSpherePoly d t) := FiniteDimensional.proper ℝ _
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq (E := zeroMeanSpherePoly d t) zero_le_one
  obtain ⟨P_min, hP_min_S, hP_min_le⟩ :=
    (isCompact_sphere (0 : zeroMeanSpherePoly d t) 1).exists_isMinOn
      ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀⟩ (continuous_sphericalGradL1Norm d t).continuousOn
  have hP_ne0 : P_min ≠ 0 := fun h ↦ by
    have hn := mem_sphere_zero_iff_norm.mp hP_min_S; simp [h] at hn
  have hc_pos : 0 < sphericalGradL1Norm d t P_min :=
    lt_of_le_of_ne (sphericalGradL1Norm_nonneg d t P_min)
      (Ne.symm fun hz ↦ hP_ne0 (eq_zero_of_sphericalGradL1Norm_eq_zero hd hz))
  set c := sphericalGradL1Norm d t P_min
  refine isBounded_iff_forall_norm_le.mpr ⟨1 / c, fun P hP ↦ ?_⟩
  by_cases hP0 : P = 0
  · simp [hP0, hc_pos.le]
  have hnorm_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hmin : c ≤ sphericalGradL1Norm d t (‖P‖⁻¹ • P) :=
    hP_min_le (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hP0))
  rw [sphericalGradL1Norm_smul, abs_inv, abs_of_pos hnorm_pos] at hmin
  have hmul : c * ‖P‖ ≤ sphericalGradL1Norm d t P := by
    have h := mul_le_mul_of_nonneg_left hmin hnorm_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul, mul_comm] at h
  rw [le_div_iff₀ hc_pos, mul_comm]
  exact hmul.trans (mem_sphericalGradUnitBall_iff.mp hP).le

/-- Boundedness of the image of `Quadrature.sphericalGradUnitBall` in `zeroMeanSpherePolyLp d t`
for $d \ge 1$. -/
theorem isBounded_image_equivLp_sphericalGradUnitBall {d t : ℕ} (hd : 1 ≤ d) :
    Bornology.IsBounded (zeroMeanSpherePolyEquivLp d t '' sphericalGradUnitBall d t) := by
  let e : zeroMeanSpherePoly d t →L[ℝ] zeroMeanSpherePolyLp d t :=
    (zeroMeanSpherePolyEquivLp d t).toContinuousLinearEquiv
  exact e.lipschitzWith.isBounded_image (isBounded_sphericalGradUnitBall hd)

private def coordZeroMeanSpherePoly {d t : ℕ} (ht : 1 ≤ t) :
    { q : zeroMeanSpherePoly d t // q ≠ 0 ∧ q.1 = sphereEval (X 0) } := by
  let P₀ : MvPolynomial (Fin (d + 1)) ℝ := X 0
  have hmem_poly : sphereEval P₀ ∈ unitSpherePolySubmodule d t :=
    mem_unitSpherePolySubmodule_iff.mpr ⟨P₀, by simp [P₀, totalDegree_X, ht], rfl⟩
  have hmean : ∫ x : UnitSphere d, sphereEval P₀ x ∂(sphereProbMeasure d) = 0 := by
    rw [sphereProbMeasure_def]
    have hvec := integral_coe_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin (d + 1)))
    have hint_vec : Integrable (fun y : UnitSphere d ↦ (y : EuclideanSpace ℝ (Fin (d + 1))))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hclm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).integral_comp_comm hint_vec
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) hvec
    simp only [PiLp.zero_apply] at h0
    rw [show (fun x : UnitSphere d ↦ sphereEval P₀ x) = fun x ↦ x.1 0 by
      ext x; simp [P₀, sphereEval_apply]]
    exact hclm.trans h0
  let q₀ : zeroMeanSpherePoly d t :=
    ⟨sphereEval P₀, mem_zeroMeanSpherePoly_iff.mpr ⟨hmem_poly, hmean⟩⟩
  refine ⟨q₀, fun h0 ↦ ?_, rfl⟩
  let e₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have he : q₀.1 e₀ = 0 := by rw [h0]; rfl
  simp [q₀, P₀, e₀, sphereEval_apply] at he

/-- Sharpness of $1 \le d$ in `Quadrature.isBounded_sphericalGradUnitBall`: when $d = 0$ and
$1 \le t$, `sphericalGradUnitBall 0 t` is unbounded. -/
theorem not_isBounded_sphericalGradUnitBall_zero {t : ℕ} (ht : 1 ≤ t) :
    ¬ Bornology.IsBounded (sphericalGradUnitBall 0 t) := by
  obtain ⟨q₀, hq₀_ne, hq₀_eq⟩ := coordZeroMeanSpherePoly (d := 0) ht
  have hgrad_q₀ : sphericalGradL1Norm 0 t q₀ = 0 := by
    rw [sphericalGradL1Norm_def, hq₀_eq]
    have hpt0 : ∀ x : UnitSphere 0,
        sphericalGrad (sphereEval (X 0 : MvPolynomial (Fin 1) ℝ)) x = 0 := fun x ↦ by
      have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_abs] at hx_norm
      have hx_sq : (x.1 0) ^ 2 = 1 := by nlinarith [sq_abs (x.1 0)]
      have hg0 : ((X 0 : MvPolynomial (Fin 1) ℝ).euclideanGrad x.1) 0 = 1 := by
        simp [euclideanGrad_apply, pderiv_X]
      have hin : ⟪x.1, (X 0 : MvPolynomial (Fin 1) ℝ).euclideanGrad x.1⟫ = x.1 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hg0, one_mul]
      ext i; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
      rw [sphericalGrad_sphereEval, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        hg0, hin, smul_eq_mul]; linarith
    change ∫ x : UnitSphere 0,
      ‖sphericalGrad (sphereEval (X 0 : MvPolynomial (Fin 1) ℝ)) x‖ ∂(sphereProbMeasure 0) = 0
    simp [hpt0]
  intro hbdd; obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hnorm_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀_ne
  set c : ℝ := (|R| + 1) / ‖q₀‖
  have hc_mem : c • q₀ ∈ sphericalGradUnitBall 0 t := by
    rw [mem_sphericalGradUnitBall_iff, sphericalGradL1Norm_smul, hgrad_q₀, mul_zero]
    exact zero_lt_one
  have hle := hR (c • q₀) hc_mem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hnorm_pos),
    div_mul_cancel₀ _ hnorm_pos.ne'] at hle
  linarith [le_abs_self R]

/-- Frontier characterization $P \in \partial\Omega \iff \|P\|_\nabla = 1$. -/
theorem mem_frontier_sphericalGradUnitBall_iff {d t : ℕ} {P : zeroMeanSpherePoly d t} :
    P ∈ frontier (sphericalGradUnitBall d t) ↔ sphericalGradL1Norm d t P = 1 := by
  rw [frontier, (isOpen_sphericalGradUnitBall d t).interior_eq]
  refine ⟨fun ⟨hcl, hnot⟩ ↦ ?_,
    fun heq1 ↦ ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by simp [heq1]⟩⟩
  · have hle : sphericalGradL1Norm d t P ≤ 1 :=
      closure_minimal (fun _ hQ ↦ (mem_sphericalGradUnitBall_iff.mp hQ).le)
        (isClosed_le (continuous_sphericalGradL1Norm d t) continuous_const) hcl
    exact le_antisymm hle (not_lt.mp fun h ↦ hnot (mem_sphericalGradUnitBall_iff.mpr h))
  · have hnorm_pos : 0 < ‖P‖ := norm_pos_iff.mpr fun h0 ↦
      zero_ne_one (by rwa [h0, sphericalGradL1Norm_zero] at heq1)
    set δ : ℝ := min (1 / 2) (ε / (2 * ‖P‖))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_lt1 : 0 < 1 - δ := by linarith [min_le_left (1 / 2) (ε / (2 * ‖P‖))]
    refine ⟨(1 - δ) • P, ?_, ?_⟩
    · rw [mem_sphericalGradUnitBall_iff, sphericalGradL1Norm_smul, abs_of_pos hδ_lt1,
        heq1, mul_one]; linarith
    · rw [dist_eq_norm, show P - (1 - δ) • P = δ • P by rw [sub_smul, one_smul, sub_sub_cancel],
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      calc δ * ‖P‖ ≤ (ε / (2 * ‖P‖)) * ‖P‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
        _ = ε / 2 := by field_simp [hnorm_pos.ne']
        _ < ε := half_lt_self hε

/-- Nonemptiness of $\partial\Omega$ when $d \ge 1$ and $t \ge 1$. -/
theorem nonempty_frontier_sphericalGradUnitBall {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    (frontier (sphericalGradUnitBall d t)).Nonempty := by
  obtain ⟨q₀, hq₀_ne, _⟩ := coordZeroMeanSpherePoly (d := d) ht
  have hpos : 0 < sphericalGradL1Norm d t q₀ :=
    lt_of_le_of_ne (sphericalGradL1Norm_nonneg d t q₀)
      (Ne.symm fun hz ↦ hq₀_ne (eq_zero_of_sphericalGradL1Norm_eq_zero hd hz))
  refine ⟨(sphericalGradL1Norm d t q₀)⁻¹ • q₀, mem_frontier_sphericalGradUnitBall_iff.mpr ?_⟩
  rw [sphericalGradL1Norm_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- Compactness of $\partial\Omega$ for $d \ge 1$. -/
theorem isCompact_frontier_sphericalGradUnitBall {d t : ℕ} (hd : 1 ≤ d) :
    IsCompact (frontier (sphericalGradUnitBall d t)) := by
  have _ : ProperSpace (zeroMeanSpherePoly d t) := FiniteDimensional.proper ℝ _
  exact Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    ((isBounded_sphericalGradUnitBall hd).closure.subset frontier_subset_closure)

/-! ### 4. Topological Spherical Design Criterion -/

/-- **Topological Spherical Design Criterion**: if $d \ge 1$, $N \ge 1$, and
$F : \mathcal{P}_t(S^d) \to (S^d)^N$ is continuous such that $\sum_{i=1}^N P(F(P)_i) > 0$ for
every $P \in \partial\Omega$, then there exists an $N$-point spherical $t$-design on $S^d$. -/
theorem exists_isSphericalDesign_of_continuous_sum_pos_on_frontier {d t N : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N) {F : zeroMeanSpherePoly d t → Fin N → UnitSphere d}
    (hF : Continuous F)
    (hpos : ∀ P ∈ frontier (sphericalGradUnitBall d t), 0 < ∑ i : Fin N, P.1 (F P i)) :
    ∃ x : Fin N → UnitSphere d, IsSphericalDesign d t x := by
  let e : zeroMeanSpherePoly d t ≃L[ℝ] zeroMeanSpherePolyLp d t :=
    (zeroMeanSpherePolyEquivLp d t).toContinuousLinearEquiv
  let Ω_Lp : Set (zeroMeanSpherePolyLp d t) :=
    zeroMeanSpherePolyEquivLp d t '' sphericalGradUnitBall d t
  have hΩ_open : IsOpen Ω_Lp := e.toHomeomorph.isOpenMap _ (isOpen_sphericalGradUnitBall d t)
  have hΩ_bdd : Bornology.IsBounded Ω_Lp := isBounded_image_equivLp_sphericalGradUnitBall hd
  have h0_Lp : (0 : zeroMeanSpherePolyLp d t) ∈ Ω_Lp :=
    ⟨0, zero_mem_sphericalGradUnitBall d t, map_zero (zeroMeanSpherePolyEquivLp d t)⟩
  let L : (Fin N → UnitSphere d) → zeroMeanSpherePolyLp d t :=
    fun x ↦ ∑ i : Fin N, reproducingPolyLp d t (x i)
  have hL_cont : Continuous L := by
    suffices ∀ s : Finset (Fin N),
        Continuous (fun x : Fin N → UnitSphere d ↦ ∑ i ∈ s, reproducingPolyLp d t (x i)) from
      this univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [sum_insert hi]
      exact ((continuous_reproducingPolyLp d t).comp (continuous_apply i)).add ih
  let g : zeroMeanSpherePolyLp d t → zeroMeanSpherePolyLp d t := fun Q ↦ L (F (e.symm Q))
  have hg_cont : Continuous g := hL_cont.comp (hF.comp e.symm.continuous)
  have hpos_Lp : ∀ Q ∈ frontier Ω_Lp, 0 < ⟪Q, g Q⟫ := fun Q hQ ↦ by
    have hP_cl : e.symm Q ∈ closure (sphericalGradUnitBall d t) := by
      refine closure_minimal ?_ (isClosed_closure.preimage e.symm.continuous) hQ.1
      rintro _ ⟨P, hP, rfl⟩; change e.symm (e P) ∈ closure (sphericalGradUnitBall d t)
      rw [e.symm_apply_apply]; exact subset_closure hP
    have hP_not_int : e.symm Q ∉ interior (sphericalGradUnitBall d t) := by
      rw [(isOpen_sphericalGradUnitBall d t).interior_eq]
      intro hmem; apply hQ.2; rw [hΩ_open.interior_eq]; exact ⟨e.symm Q, hmem, e.apply_symm_apply Q⟩
    have hinner : ⟪Q, g Q⟫ = ∑ i : Fin N, (e.symm Q).1 (F (e.symm Q) i) := by
      dsimp only [g, L]; rw [inner_sum]
      exact sum_congr rfl fun i _ ↦ inner_reproducingPolyLp d t (F (e.symm Q) i) Q
    rw [hinner]; exact hpos (e.symm Q) ⟨hP_cl, hP_not_int⟩
  obtain ⟨Q, _, hgQ⟩ := InnerProductSpace.exists_zero_of_inner_pos_on_frontier
    hΩ_open hΩ_bdd h0_Lp hg_cont hpos_Lp
  exact ⟨F (e.symm Q),
    (isSphericalDesign_iff_sum_reproducingPolyLp_eq_zero d t hN (F (e.symm Q))).mpr hgQ⟩

/-! ### 5. Open Conjecture on Optimal-Order Nested Spherical Designs -/

/-- **Optimal-Order Nested Spherical Designs Conjecture** (R. Zheng and X. Zhuang, "On the
existence and estimates of nested spherical designs", *Applied and Computational Harmonic
Analysis*, 2024, Section 5): there exists $C > 0$ depending only on $d$ such that for all
$1 \le t_1 < t$, an $M$-point spherical $t_1$-design of size $M = C t_1^d$ extends by $N$ points
to an $(N + M)$-point spherical $t$-design of size $N + M = C t^d$. -/
def NestedSphericalDesignConjecture (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ⦃t₁ t : ℕ⦄, 1 ≤ t₁ → t₁ < t →
    ∃ (M N : ℕ) (y : Fin M → UnitSphere d) (x : Fin N → UnitSphere d),
      IsSphericalDesign d t₁ y ∧ IsSphericalDesign d t (Fin.append x y) ∧
        (M : ℝ) = C * (t₁ : ℝ) ^ d ∧ ((N + M : ℕ) : ℝ) = C * (t : ℝ) ^ d

theorem nestedSphericalDesignConjecture_def (d : ℕ) :
    NestedSphericalDesignConjecture d =
      (∃ C : ℝ, 0 < C ∧ ∀ ⦃t₁ t : ℕ⦄, 1 ≤ t₁ → t₁ < t →
        ∃ (M N : ℕ) (y : Fin M → UnitSphere d) (x : Fin N → UnitSphere d),
          IsSphericalDesign d t₁ y ∧ IsSphericalDesign d t (Fin.append x y) ∧
            (M : ℝ) = C * (t₁ : ℝ) ^ d ∧ ((N + M : ℕ) : ℝ) = C * (t : ℝ) ^ d) := by rfl

@[simp, grind =]
theorem nestedSphericalDesignConjecture_iff {d : ℕ} :
    NestedSphericalDesignConjecture d ↔
      ∃ C : ℝ, 0 < C ∧ ∀ ⦃t₁ t : ℕ⦄, 1 ≤ t₁ → t₁ < t →
        ∃ (M N : ℕ) (y : Fin M → UnitSphere d) (x : Fin N → UnitSphere d),
          IsSphericalDesign d t₁ y ∧ IsSphericalDesign d t (Fin.append x y) ∧
            (M : ℝ) = C * (t₁ : ℝ) ^ d ∧ ((N + M : ℕ) : ℝ) = C * (t : ℝ) ^ d := by rfl

end Quadrature

end
