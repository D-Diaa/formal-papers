/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanMirror.RelativeSmooth
public import PaperLib.Optimization.FirstOrder.BregmanMirror.SubgradBregman
public import PaperLib.Optimization.FirstOrder.BregmanMirror.SymmetryDual
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Differentiability

/-!
# Subgradient Bregman Calculus, Symmetry Witnesses, and Three-Point Descent

Extensions of `PaperLib.Optimization.subgradBregman` (from `SubgradBregman.lean`) and
`PaperLib.Optimization.bregmanSymmetryCoeff` (from `SymmetryDual.lean`) on real inner product
spaces: algebraic rules, symmetrized Bregman divergences, dimension-free Fenchel–Young conjugate
duality and strong-convexity quadratic lower bounds, the scalar Boltzmann–Shannon extremal witness
($\alpha(\omega_{\mathrm{BS}}) = 0$), the extended three-point relative smoothness descent
equivalence (including boundary comparison points for convex objectives), and a two-dimensional
relative-interior versus topological-interior subdifferential sharpness counterexample.

## Main declarations

- **Subgradient & symmetrized Bregman divergences**:
  `PaperLib.Optimization.subgradBregman_zero_subgrad`,
  `PaperLib.Optimization.subgradBregman_add_const`, `PaperLib.Optimization.subgradBregman_add`,
  `PaperLib.Optimization.subgradBregman_smul`, `PaperLib.Optimization.subgradBregman_coe`,
  `PaperLib.Optimization.subgradBregman_eq_erealBregmanDiv_of_isLegendre`,
  `PaperLib.Optimization.subgradBregman_eq_erealBregmanDiv_of_mem_subdifferential_isLegendre`,
  `PaperLib.Optimization.subgradBregman_halfNormSq`,
  `PaperLib.Optimization.mem_subdifferential_iff_subgradBregman_nonneg`,
  `PaperLib.Optimization.mem_subdifferential_iff_subgradBregman_nonneg_of_ne_bot`,
  `PaperLib.Optimization.subgradBregman_three_point_le_of_mem_subdifferential`,
  `PaperLib.Optimization.erealBregmanDiv_sub_three_point_of_isLegendre`,
  `PaperLib.Optimization.erealSymmBregmanDiv`,
  `PaperLib.Optimization.erealSymmBregmanDiv_eq_inner`,
  `PaperLib.Optimization.erealSymmBregmanDiv_nonneg_of_mem_subdifferential`,
  `PaperLib.Optimization.mem_subdifferential_fenchelConjugate_inner`,
  `PaperLib.Optimization.subgradBregman_eq_fenchelConjugate`,
  `PaperLib.Optimization.half_mul_norm_sq_le_subgradBregman_of_strongConvexOn`,
  `PaperLib.Optimization.half_mul_norm_sq_le_subgradBregman_of_strongConvexOn_fenchelConjugate`.
- **Symmetry coefficient extensions & extremal witnesses**:
  `PaperLib.Optimization.bregmanSymmetryCoeff_mem_Icc`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_halfNormSq_eq_one`,
  `PaperLib.Optimization.boltzmannShannon1D`, `PaperLib.Optimization.effDom_boltzmannShannon1D`,
  `PaperLib.Optimization.interior_effDom_boltzmannShannon1D`,
  `PaperLib.Optimization.inGamma0_boltzmannShannon1D`,
  `PaperLib.Optimization.isLegendre_boltzmannShannon1D`,
  `PaperLib.Optimization.erealBregmanDiv_boltzmannShannon1D`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_boltzmannShannon1D`.
- **Extended three-point descent & interior sharpness**:
  `PaperLib.Optimization.isRelSmoothOn_iff_three_point_descent`,
  `PaperLib.Optimization.convexOn_sub_iff_three_point_descent`,
  `PaperLib.Optimization.ereal_three_point_descent_of_isRelSmoothOn`,
  `PaperLib.Optimization.ereal_three_point_descent_of_convex`,
  `PaperLib.Optimization.ereal_two_point_descent_of_isRelSmoothOn`,
  `PaperLib.Optimization.ereal_two_point_descent_of_convexOn_sub`,
  `PaperLib.Optimization.ereal_two_point_descent_halfNormSq`,
  `PaperLib.Optimization.ereal_three_point_descent_halfNormSq`, `PaperLib.Optimization.lineQuad2D`,
  `PaperLib.Optimization.inGamma0_lineQuad2D`,
  `PaperLib.Optimization.intrinsicInterior_effDom_lineQuad2D`,
  `PaperLib.Optimization.nonempty_intrinsicInterior_effDom_lineQuad2D`,
  `PaperLib.Optimization.interior_effDom_lineQuad2D_eq_empty`,
  `PaperLib.Optimization.mem_subdifferential_lineQuad2D`,
  `PaperLib.Optimization.infinite_subdifferential_lineQuad2D`,
  `PaperLib.Optimization.exists_subgradBregman_pos`,
  `PaperLib.Optimization.exists_subgradBregman_neg`.
-/

public section

open Filter Metric Set Topology
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsEssentiallySmooth IsEssentiallyStrictlyConvex IsLegendre)
open scoped InnerProductSpace
open _root_.Optimization (subgradBregmanDiv subgradBregmanDiv_def)

namespace PaperLib.Optimization

/-! ### Generalized Subgradient and Symmetrized Bregman Divergences -/

section SubgradBregman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vanishing-slope specialization: $D_R^0(x, y) = (R(x))_{\mathbb{R}} - (R(y))_{\mathbb{R}}$.
-/
@[simp, grind =] theorem subgradBregman_zero_subgrad (R : E → EReal) (x y : E) :
    subgradBregman R 0 x y = (R x).toReal - (R y).toReal := by
  simp [subgradBregman_def]

private lemma toReal_add_coe_of_finite {a : EReal} (hb : a ≠ ⊥) (ht : a ≠ ⊤) (c : ℝ) :
    (a + (c : EReal)).toReal = a.toReal + c := by
  rw [← EReal.coe_toReal ht hb, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]

private lemma toReal_coe_mul (c : ℝ) (a : EReal) :
    ((c : EReal) * a).toReal = c * a.toReal := by
  induction a with
  | bot =>
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · simp [EReal.coe_mul_bot_of_neg hc]
    · simp
    · simp [EReal.coe_mul_bot_of_pos hc]
  | coe r => rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]
  | top =>
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · simp [EReal.coe_mul_top_of_neg hc]
    · simp
    · simp [EReal.coe_mul_top_of_pos hc]

/-- Adding a real constant to `R` leaves `subgradBregman` invariant at finite points. -/
theorem subgradBregman_add_const {R : E → EReal} {x y : E} (hx_bot : R x ≠ ⊥)
    (hx_top : R x ≠ ⊤) (hy_bot : R y ≠ ⊥) (hy_top : R y ≠ ⊤) (c : ℝ) (p : E) :
    subgradBregman (fun z ↦ R z + (c : EReal)) p x y = subgradBregman R p x y := by
  rw [subgradBregman_def, subgradBregman_def,
    toReal_add_coe_of_finite hx_bot hx_top c, toReal_add_coe_of_finite hy_bot hy_top c]; ring

/-- Additivity of `subgradBregman` in `(R, p)` at finite points of both potentials. -/
theorem subgradBregman_add {R₁ R₂ : E → EReal} {x y : E}
    (h₁x_b : R₁ x ≠ ⊥) (h₁x_t : R₁ x ≠ ⊤) (h₁y_b : R₁ y ≠ ⊥) (h₁y_t : R₁ y ≠ ⊤)
    (h₂x_b : R₂ x ≠ ⊥) (h₂x_t : R₂ x ≠ ⊤) (h₂y_b : R₂ y ≠ ⊥) (h₂y_t : R₂ y ≠ ⊤) (p₁ p₂ : E) :
    subgradBregman (fun z ↦ R₁ z + R₂ z) (p₁ + p₂) x y =
      subgradBregman R₁ p₁ x y + subgradBregman R₂ p₂ x y := by
  rw [subgradBregman_def, subgradBregman_def, subgradBregman_def,
    EReal.toReal_add h₁x_t h₁x_b h₂x_t h₂x_b, EReal.toReal_add h₁y_t h₁y_b h₂y_t h₂y_b,
    inner_add_left]; ring

/-- Homogeneity of `subgradBregman` under real scalar multiplication of `(R, p)`. -/
theorem subgradBregman_smul (R : E → EReal) (c : ℝ) (p x y : E) :
    subgradBregman (fun z ↦ (c : EReal) * R z) (c • p) x y = c * subgradBregman R p x y := by
  rw [subgradBregman_def, subgradBregman_def, toReal_coe_mul, toReal_coe_mul,
    real_inner_smul_left]; ring

/-- Coercing a real-valued potential `f : E → ℝ` into `EReal` identifies `subgradBregman` with
`subgradBregmanDiv`. -/
@[simp] theorem subgradBregman_coe (f : E → ℝ) (p x y : E) :
    subgradBregman (fun z ↦ (f z : EReal)) p x y = subgradBregmanDiv f p x y := by
  rw [subgradBregman_def, subgradBregmanDiv_def, EReal.toReal_coe, EReal.toReal_coe]

/-- For a Legendre $\Gamma_0(E)$ kernel on finite-dimensional $E$, `subgradBregman` with
`gradient (ω ·).toReal y` at $y \in \mathrm{int}(\mathrm{dom}\,\omega)$ equals `erealBregmanDiv`. -/
theorem subgradBregman_eq_erealBregmanDiv_of_isLegendre [FiniteDimensional ℝ E]
    {ω : E → EReal} (hω : InGamma0 ω) (hleg : IsLegendre ω) {y : E}
    (hy : y ∈ interior {z : E | ω z ≠ ⊤}) (x : E) :
    subgradBregman ω (gradient (fun z ↦ (ω z).toReal) y) x y = erealBregmanDiv ω x y :=
  subgradBregman_eq_erealBregmanDiv (differentiableAt_toReal_of_isLegendre hω hleg y hy) x

/-- For a Legendre $\Gamma_0(E)$ kernel on finite-dimensional $E$, any subgradient
$p \in \partial\omega(y)$ forces $y \in \mathrm{int}(\mathrm{dom}\,\omega)$ and
$D_\omega^p(x, y) = D_\omega(x, y)$. -/
theorem subgradBregman_eq_erealBregmanDiv_of_mem_subdifferential_isLegendre
    [FiniteDimensional ℝ E] {ω : E → EReal} (hω : InGamma0 ω) (hleg : IsLegendre ω) {p y : E}
    (hp : p ∈ subdifferential (innerₗ E) ω y) (x : E) :
    subgradBregman ω p x y = erealBregmanDiv ω x y := by
  have hy : y ∈ interior {z : E | ω z ≠ ⊤} := by
    by_contra hnot
    rw [subdifferential_eq_empty_of_notMem_interior hω hleg.isEssentiallySmooth hnot] at hp
    exact hp
  rw [(mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hy).mp hp]
  exact subgradBregman_eq_erealBregmanDiv_of_isLegendre hω hleg hy x

/-- Explicit formula for `subgradBregman` on `VariationalAnalysis.halfNormSq` with anchor slope
`y`. -/
theorem subgradBregman_halfNormSq (x y : E) :
    subgradBregman (VariationalAnalysis.halfNormSq : E → EReal) y x y =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [subgradBregman_def, VariationalAnalysis.toReal_halfNormSq,
    VariationalAnalysis.toReal_halfNormSq, inner_sub_right, real_inner_self_eq_norm_sq, one_div]
  have h := norm_sub_sq_real x y; rw [real_inner_comm] at h; linarith

/-- Exact characterization of convex subgradient membership in terms of nonnegativity of
`subgradBregman` across the effective domain. -/
theorem mem_subdifferential_iff_subgradBregman_nonneg {R : E → EReal} {p y : E} :
    p ∈ subdifferential (innerₗ E) R y ↔
      (∀ z, R z ≠ ⊥) ∧ R y ≠ ⊤ ∧ ∀ x, R x ≠ ⊤ → 0 ≤ subgradBregman R p x y := by
  refine ⟨fun hp ↦ ⟨TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ E) hp,
      TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hp,
      fun x hx ↦ subgradBregman_nonneg hp hx⟩,
    fun ⟨hbot, hy_top, hnn⟩ ↦
      (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hy_top).mpr
        fun x hx ↦ ?_⟩
  have h := hnn x hx; rw [subgradBregman_def] at h
  rw [innerₗ_apply_apply, real_inner_comm]; linarith

/-- For a potential never taking the value $\bot$, $p \in \partial R(y)$ holds iff $R(y) \ne \top$
and $0 \le D_R^p(x, y)$ for all $x \in \mathrm{dom}\,R$. -/
theorem mem_subdifferential_iff_subgradBregman_nonneg_of_ne_bot {R : E → EReal}
    (hbot : ∀ z, R z ≠ ⊥) {p y : E} :
    p ∈ subdifferential (innerₗ E) R y ↔
      R y ≠ ⊤ ∧ ∀ x, R x ≠ ⊤ → 0 ≤ subgradBregman R p x y := by
  rw [mem_subdifferential_iff_subgradBregman_nonneg]; exact and_iff_right hbot

/-- Subgradient three-point inequality: when $x^\star \in \partial R(x)$ and $R(y) \ne \top$,
$D_R^{y^\star}(z, y) + \langle x^\star - y^\star, y - z \rangle \le D_R^{x^\star}(z, x)$. -/
theorem subgradBregman_three_point_le_of_mem_subdifferential {R : E → EReal}
    {xStar yStar z x y : E} (hxStar : xStar ∈ subdifferential (innerₗ E) R x) (hy : R y ≠ ⊤) :
    subgradBregman R yStar z y + ⟪xStar - yStar, y - z⟫_ℝ ≤
      subgradBregman R xStar z x := by
  have h3 := subgradBregman_three_point R xStar yStar z x y
  have hneg : ⟪yStar - xStar, z - y⟫_ℝ = ⟪xStar - yStar, y - z⟫_ℝ := by
    rw [show yStar - xStar = -(xStar - yStar) by abel, inner_neg_left,
      show z - y = -(y - z) by abel, inner_neg_right, neg_neg]
  linarith [subgradBregman_nonneg hxStar hy]

/-- Smooth Legendre three-point identity: for a Legendre $\Gamma_0(E)$ potential $h$ on
finite-dimensional $E$ and $x, y \in \mathrm{int}(\mathrm{dom}\,h)$,
$D_h(z, x) - D_h(z, y) - D_h(y, x) = \langle \nabla h(x) - \nabla h(y), y - z \rangle$. -/
theorem erealBregmanDiv_sub_three_point_of_isLegendre [FiniteDimensional ℝ E] {h : E → EReal}
    (hh : InGamma0 h) (hleg : IsLegendre h) {x y : E}
    (hx : x ∈ interior {w : E | h w ≠ ⊤}) (hy : y ∈ interior {w : E | h w ≠ ⊤}) (z : E) :
    erealBregmanDiv h z x - erealBregmanDiv h z y - erealBregmanDiv h y x =
      ⟪gradient (fun u ↦ (h u).toReal) x - gradient (fun u ↦ (h u).toReal) y, y - z⟫_ℝ := by
  have h3 := erealBregmanDiv_three_point (differentiableAt_toReal_of_isLegendre hh hleg y hy)
    (differentiableAt_toReal_of_isLegendre hh hleg x hx) z
  have hneg : ⟪gradient (fun u ↦ (h u).toReal) y - gradient (fun u ↦ (h u).toReal) x,
      z - y⟫_ℝ =
      ⟪gradient (fun u ↦ (h u).toReal) x - gradient (fun u ↦ (h u).toReal) y, y - z⟫_ℝ := by
    rw [show gradient (fun u ↦ (h u).toReal) y - gradient (fun u ↦ (h u).toReal) x =
      -(gradient (fun u ↦ (h u).toReal) x - gradient (fun u ↦ (h u).toReal) y) by abel,
      inner_neg_left, show z - y = -(y - z) by abel, inner_neg_right, neg_neg]
  linarith

/-- Symmetrized generalized Bregman divergence
$S_R^{p, q}(u, v) = D_R^q(u, v) + D_R^p(v, u)$ with anchor slopes $p$ at $u$ and $q$ at $v$. -/
@[expose] noncomputable def erealSymmBregmanDiv (R : E → EReal) (p q u v : E) : ℝ :=
  subgradBregman R q u v + subgradBregman R p v u

theorem erealSymmBregmanDiv_def (R : E → EReal) (p q u v : E) :
    erealSymmBregmanDiv R p q u v = subgradBregman R q u v + subgradBregman R p v u := rfl

@[simp, grind =] theorem erealSymmBregmanDiv_self (R : E → EReal) (p q u : E) :
    erealSymmBregmanDiv R p q u u = 0 := by simp [erealSymmBregmanDiv_def]

theorem erealSymmBregmanDiv_comm (R : E → EReal) (p q u v : E) :
    erealSymmBregmanDiv R p q u v = erealSymmBregmanDiv R q p v u := add_comm _ _

/-- Algebraic inner-product identity for the symmetrized generalized Bregman divergence:
$S_R^{p, q}(u, v) = \langle p - q, u - v \rangle$. -/
theorem erealSymmBregmanDiv_eq_inner (R : E → EReal) (p q u v : E) :
    erealSymmBregmanDiv R p q u v = ⟪p - q, u - v⟫_ℝ :=
  (add_comm _ _).trans (subgradBregman_add_symm R p q u v)

/-- Nonnegativity of the symmetrized generalized Bregman divergence for subgradient pairs
$p \in \partial R(u)$ and $q \in \partial R(v)$. -/
theorem erealSymmBregmanDiv_nonneg_of_mem_subdifferential {R : E → EReal} {p q u v : E}
    (hp : p ∈ subdifferential (innerₗ E) R u) (hq : q ∈ subdifferential (innerₗ E) R v) :
    0 ≤ erealSymmBregmanDiv R p q u v :=
  add_nonneg
    (subgradBregman_nonneg hq (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hp))
    (subgradBregman_nonneg hp (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hq))

/-- Conjugate-subgradient reciprocity specialized to the symmetric inner-product pairing
`innerₗ E`: $p \in \partial R(x) \implies x \in \partial R^\star(p)$. -/
theorem mem_subdifferential_fenchelConjugate_inner {R : E → EReal} {p x : E}
    (hp : p ∈ subdifferential (innerₗ E) R x) :
    x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) R) p := by
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext u v; simp only [LinearMap.flip_apply, innerₗ_apply_apply]; exact real_inner_comm u v
  simpa only [hflip] using
    TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) hp

/-- **Fenchel–Young conjugate Bregman duality**: if $p \in \partial R(x)$ and
$q \in \partial R(y)$, then $D_R^q(x, y) = D_{R^\star}^x(q, p)$. -/
theorem subgradBregman_eq_fenchelConjugate {R : E → EReal} {p q x y : E}
    (hp : p ∈ subdifferential (innerₗ E) R x) (hq : q ∈ subdifferential (innerₗ E) R y) :
    subgradBregman R q x y =
      subgradBregman (fenchelConjugate (innerₗ E) R) x q p := by
  have hxp := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hp
  have hyq := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hq
  rw [innerₗ_apply_apply] at hxp hyq
  rw [subgradBregman_def, subgradBregman_def, inner_sub_right, inner_sub_right,
    real_inner_comm y q, real_inner_comm q x]
  linarith

/-- Primal quadratic lower bound for `subgradBregman`: if `(R ·).toReal` is $\nu$-strongly
convex on $S \subseteq \mathrm{dom}\,R$ with $x, y \in S$ and $p \in \partial R(y)$, then
$(\nu / 2) \|x - y\|^2 \le D_R^p(x, y)$. -/
theorem half_mul_norm_sq_le_subgradBregman_of_strongConvexOn {R : E → EReal} {S : Set E}
    {ν : ℝ} (hconv : StrongConvexOn S ν (fun w ↦ (R w).toReal))
    (hS_dom : S ⊆ {w : E | R w ≠ ⊤}) {p x y : E} (hxS : x ∈ S) (hyS : y ∈ S)
    (hp : p ∈ subdifferential (innerₗ E) R y) :
    (ν / 2) * ‖x - y‖ ^ 2 ≤ subgradBregman R p x y := by
  have hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t) * ((ν / 2) * ‖x - y‖ ^ 2) ≤ subgradBregman R p x y := fun t ht ↦ by
    set wt : E := (1 - t) • y + t • x
    have hwt_S : wt ∈ S := hconv.1 hyS hxS (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hp (hS_dom hwt_S)
    have hsc := hconv.2 hyS hxS (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hdiff : wt - y = t • (x - y) := by simp only [wt]; module
    rw [innerₗ_apply_apply, hdiff, real_inner_smul_left, real_inner_comm] at hsub
    simp only [smul_eq_mul, norm_sub_rev y x] at hsc
    have hmul : t * ((1 - t) * ((ν / 2) * ‖x - y‖ ^ 2)) ≤
        t * ((R x).toReal - (R y).toReal - ⟪p, x - y⟫_ℝ) := by linarith
    rw [subgradBregman_def]; exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * ((ν / 2) * ‖x - y‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * ((ν / 2) * ‖x - y‖ ^ 2))) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousWithinAt
  simpa using le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hstep)

/-- **Dual strong-convexity quadratic lower bound**: if $(R^\star(\cdot))_{\mathbb{R}}$ is
$\nu$-strongly convex on $S \subseteq \mathrm{dom}\,R^\star$ with $p, q \in S$,
$p \in \partial R(x)$, and $q \in \partial R(y)$, then
$(\nu / 2) \|p - q\|^2 \le D_R^q(x, y)$. -/
theorem half_mul_norm_sq_le_subgradBregman_of_strongConvexOn_fenchelConjugate
    {R : E → EReal} {S : Set E} {ν : ℝ}
    (hconv : StrongConvexOn S ν (fun w ↦ (fenchelConjugate (innerₗ E) R w).toReal))
    (hS_dom : S ⊆ {w : E | fenchelConjugate (innerₗ E) R w ≠ ⊤}) {p q x y : E}
    (hpS : p ∈ S) (hqS : q ∈ S) (hp : p ∈ subdifferential (innerₗ E) R x)
    (hq : q ∈ subdifferential (innerₗ E) R y) :
    (ν / 2) * ‖p - q‖ ^ 2 ≤ subgradBregman R q x y := by
  rw [subgradBregman_eq_fenchelConjugate hp hq, norm_sub_rev p q]
  exact half_mul_norm_sq_le_subgradBregman_of_strongConvexOn hconv hS_dom hqS hpS
    (mem_subdifferential_fenchelConjugate_inner hp)

end SubgradBregman

/-! ### Bregman Symmetry Coefficient $\alpha(\omega) \in [0, 1]$ and Extremal Witnesses -/

section SymmetryCoeff

/-- For every Legendre $\Gamma_0(E)$ potential, $\alpha(\omega) \in [0, 1]$. -/
theorem bregmanSymmetryCoeff_mem_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ω : E → EReal} (hω : InGamma0 ω) (hleg : IsLegendre ω) :
    bregmanSymmetryCoeff ω ∈ Icc 0 1 :=
  ⟨bregmanSymmetryCoeff_nonneg hω hleg, bregmanSymmetryCoeff_le_one hω hleg⟩

/-- Symmetric quadratic witness: the Bregman symmetry coefficient of
`VariationalAnalysis.halfNormSq` on any nontrivial real inner product space equals $1$. -/
theorem bregmanSymmetryCoeff_halfNormSq_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    bregmanSymmetryCoeff (VariationalAnalysis.halfNormSq : E → EReal) = 1 := by
  have heq : (VariationalAnalysis.halfNormSq : E → EReal) =
      fun x : E ↦ ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) :=
    funext fun x ↦ by simp [VariationalAnalysis.halfNormSq_def, one_div]
  rw [heq]
  exact bregmanSymmetryCoeff_halfNormSq

private lemma lsc_ite_of_isClosed {X : Type*} [TopologicalSpace X] {s : Set X}
    [DecidablePred (· ∈ s)] {g : X → ℝ} (hs : IsClosed s) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ if x ∈ s then (g x : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | top => convert isClosed_univ using 1; ext x; simp
  | bot =>
    convert isClosed_empty using 1; ext x
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx]; exact EReal.bot_lt_coe _
    · rw [ite_eq_right hx]; exact bot_lt_top
  | coe r =>
    have heq : (fun x ↦ if x ∈ s then (g x : EReal) else ⊤) ⁻¹' Iic (r : EReal) =
        s ∩ {x : X | g x ≤ r} := by
      ext x; by_cases hx : x ∈ s
      · rw [mem_preimage, mem_Iic, ite_eq_left hx, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
      · rw [mem_preimage, mem_Iic, ite_eq_right hx]; simp [hx, top_le_iff, EReal.coe_ne_top]
    rw [heq]; exact hs.inter (isClosed_le hg continuous_const)

/-- One-dimensional Boltzmann–Shannon negative entropy
$\omega_{\mathrm{BS}}(x) = x \log x$ for $x \ge 0$ (with $0 \log 0 = 0$) and $\top$ for $x < 0$. -/
@[expose] noncomputable def boltzmannShannon1D : ℝ → EReal :=
  fun x ↦ if 0 ≤ x then ((x * Real.log x : ℝ) : EReal) else ⊤

theorem boltzmannShannon1D_def (x : ℝ) :
    boltzmannShannon1D x = if 0 ≤ x then ((x * Real.log x : ℝ) : EReal) else ⊤ := rfl

theorem boltzmannShannon1D_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    boltzmannShannon1D x = ((x * Real.log x : ℝ) : EReal) := ite_eq_left hx

theorem boltzmannShannon1D_of_neg {x : ℝ} (hx : x < 0) :
    boltzmannShannon1D x = ⊤ := ite_eq_right (not_le.mpr hx)

@[simp, grind =] theorem boltzmannShannon1D_zero : boltzmannShannon1D 0 = 0 := by
  simp [boltzmannShannon1D_def]

@[simp, grind =] theorem boltzmannShannon1D_one : boltzmannShannon1D 1 = 0 := by
  simp [boltzmannShannon1D_def]

private lemma boltzmannShannon1D_ne_bot (x : ℝ) : boltzmannShannon1D x ≠ ⊥ := by
  by_cases hx : 0 ≤ x
  · rw [boltzmannShannon1D_of_nonneg hx]; exact EReal.coe_ne_bot _
  · rw [boltzmannShannon1D_of_neg (lt_of_not_ge hx)]; exact top_ne_bot

theorem effDom_boltzmannShannon1D : {x : ℝ | boltzmannShannon1D x ≠ ⊤} = Ici 0 := by
  ext x; refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hlt; exact h (boltzmannShannon1D_of_neg (lt_of_not_ge hlt))
  · change boltzmannShannon1D x ≠ ⊤; rw [boltzmannShannon1D_of_nonneg hx]; exact EReal.coe_ne_top _

theorem interior_effDom_boltzmannShannon1D :
    interior {x : ℝ | boltzmannShannon1D x ≠ ⊤} = Ioi 0 := by
  rw [effDom_boltzmannShannon1D, interior_Ici]

/-- `boltzmannShannon1D` belongs to $\Gamma_0(\mathbb{R})$. -/
theorem inGamma0_boltzmannShannon1D : InGamma0 boltzmannShannon1D :=
  ⟨⟨boltzmannShannon1D_ne_bot, 0, by simp⟩,
    lsc_ite_of_isClosed (s := Ici (0 : ℝ)) isClosed_Ici Real.continuous_mul_log,
    TauCeti.convexOn_iff_convex_epigraph_ite.mp Real.convexOn_mul_log⟩

private lemma subdifferential_boltzmannShannon1D_zero :
    subdifferential (innerₗ ℝ) boltzmannShannon1D 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun g hg ↦ ?_
  set t : ℝ := Real.exp (g - 1)
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_top : boltzmannShannon1D t ≠ ⊤ := by
    rw [boltzmannShannon1D_of_nonneg ht_pos.le]; exact EReal.coe_ne_top _
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hg ht_top
  simp only [boltzmannShannon1D_zero, EReal.toReal_zero, zero_add, sub_zero, innerₗ_apply_apply,
    RCLike.inner_apply, conj_trivial, boltzmannShannon1D_of_nonneg ht_pos.le,
    EReal.toReal_coe] at hle
  rw [Real.log_exp (g - 1), mul_comm g t] at hle
  linarith [le_of_mul_le_mul_left hle ht_pos]

private lemma eq_log_add_one_of_mem_subdifferential_boltzmannShannon1D {x g : ℝ} (hx : 0 < x)
    (hg : g ∈ subdifferential (innerₗ ℝ) boltzmannShannon1D x) :
    g = Real.log x + 1 := by
  have hd : HasDerivAt (fun z : ℝ ↦ z * Real.log z) (Real.log x + 1) x :=
    Real.hasDerivAt_mul_log hx.ne'
  have hge : ∀ t ∈ Ioo (0 : ℝ) (x / 2),
      g ≤ t⁻¹ * ((x + t) * Real.log (x + t) - x * Real.log x) := fun t ht ↦ by
    have hxt : 0 ≤ x + t := by linarith [ht.1]
    have hxt_top : boltzmannShannon1D (x + t) ≠ ⊤ := by
      rw [boltzmannShannon1D_of_nonneg hxt]; exact EReal.coe_ne_top _
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hg hxt_top
    simp only [boltzmannShannon1D_of_nonneg hx.le, boltzmannShannon1D_of_nonneg hxt,
      EReal.toReal_coe, innerₗ_apply_apply, add_sub_cancel_left, RCLike.inner_apply,
      conj_trivial] at h1
    rw [le_inv_mul_iff₀ ht.1]; linarith
  have hle : ∀ t ∈ Ioo (-(x / 2)) 0,
      t⁻¹ * ((x + t) * Real.log (x + t) - x * Real.log x) ≤ g := fun t ht ↦ by
    have hxt : 0 ≤ x + t := by linarith [ht.1]
    have hxt_top : boltzmannShannon1D (x + t) ≠ ⊤ := by
      rw [boltzmannShannon1D_of_nonneg hxt]; exact EReal.coe_ne_top _
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hg hxt_top
    simp only [boltzmannShannon1D_of_nonneg hx.le, boltzmannShannon1D_of_nonneg hxt,
      EReal.toReal_coe, innerₗ_apply_apply, add_sub_cancel_left, RCLike.inner_apply,
      conj_trivial] at h1
    have hneg : (-t)⁻¹ * (x * Real.log x - (x + t) * Real.log (x + t)) ≤ g := by
      rw [inv_mul_le_iff₀ (neg_pos.mpr ht.2)]; linarith
    have heq : t⁻¹ * ((x + t) * Real.log (x + t) - x * Real.log x) =
        (-t)⁻¹ * (x * Real.log x - (x + t) * Real.log (x + t)) := by rw [inv_neg]; ring
    rwa [heq]
  have hlim_r : Tendsto (fun t : ℝ ↦ t⁻¹ * ((x + t) * Real.log (x + t) - x * Real.log x))
      (𝓝[>] 0) (𝓝 (Real.log x + 1)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have hlim_l : Tendsto (fun t : ℝ ↦ t⁻¹ * ((x + t) * Real.log (x + t) - x * Real.log x))
      (𝓝[<] 0) (𝓝 (Real.log x + 1)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_left
  exact le_antisymm
    (ge_of_tendsto hlim_r (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos hx)) hge))
    (le_of_tendsto hlim_l
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (neg_lt_zero.mpr (half_pos hx))) hle))

/-- `boltzmannShannon1D` is of Legendre type on $\mathbb{R}$. -/
theorem isLegendre_boltzmannShannon1D : IsLegendre boltzmannShannon1D := by
  have hg0 := inGamma0_boltzmannShannon1D
  have hess : IsEssentiallySmooth boltzmannShannon1D := by
    refine ⟨by rw [interior_effDom_boltzmannShannon1D]; exact ⟨1, zero_lt_one⟩,
      fun x g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ ℝ) (boltzmannShannon1D_of_neg hx)]
        at hg₁
      exact False.elim hg₁
    · rw [subdifferential_boltzmannShannon1D_zero] at hg₁; exact False.elim hg₁
    · exact (eq_log_add_one_of_mem_subdifferential_boltzmannShannon1D hx hg₁).trans
        (eq_log_add_one_of_mem_subdifferential_boltzmannShannon1D hx hg₂).symm
  have hesc : IsEssentiallyStrictlyConvex boltzmannShannon1D := by
    rw [hg0.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential,
      hg0.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn]
    intro s hs hsub
    have hs_Ici : s ⊆ Ici 0 := fun x hx ↦ by
      obtain ⟨g, hg⟩ := hsub hx
      have hnt := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hg
      rwa [← effDom_boltzmannShannon1D]
    refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hax : 0 ≤ a • x + b • y := hs_Ici (hs hx hy ha.le hb.le hab)
    simp only [boltzmannShannon1D_of_nonneg (hs_Ici hx), boltzmannShannon1D_of_nonneg (hs_Ici hy),
      boltzmannShannon1D_of_nonneg hax, EReal.toReal_coe]
    exact Real.strictConvexOn_mul_log.2 (hs_Ici hx) (hs_Ici hy) hxy ha hb hab
  exact ⟨hess, hesc⟩

/-- Explicit Kullback–Leibler formula for `erealBregmanDiv boltzmannShannon1D x y` on $(0, \infty)$:
$D_{\omega_{\mathrm{BS}}}(x, y) = x \log(x / y) - x + y$. -/
theorem erealBregmanDiv_boltzmannShannon1D {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    erealBregmanDiv boltzmannShannon1D x y = x * Real.log (x / y) - x + y := by
  have hev : (fun z : ℝ ↦ (boltzmannShannon1D z).toReal) =ᶠ[𝓝 y] fun z : ℝ ↦ z * Real.log z := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    rw [boltzmannShannon1D_of_nonneg (le_of_lt hz), EReal.toReal_coe]
  have hd : HasDerivAt (fun z : ℝ ↦ (boltzmannShannon1D z).toReal) (Real.log y + 1) y :=
    (Real.hasDerivAt_mul_log hy.ne').congr_of_eventuallyEq hev
  rw [erealBregmanDiv_def, hd.hasFDerivAt.bregmanDivergence_eq,
    boltzmannShannon1D_of_nonneg hx.le, boltzmannShannon1D_of_nonneg hy.le,
    EReal.toReal_coe, EReal.toReal_coe, Real.log_div hx.ne' hy.ne',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring

/-- Asymmetric Boltzmann–Shannon extremal witness: $\alpha(\omega_{\mathrm{BS}}) = 0$. -/
@[simp, grind =] theorem bregmanSymmetryCoeff_boltzmannShannon1D :
    bregmanSymmetryCoeff boltzmannShannon1D = 0 := by
  refine le_antisymm ?_
    (bregmanSymmetryCoeff_nonneg inGamma0_boltzmannShannon1D isLegendre_boltzmannShannon1D)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rw [zero_add]
  set x : ℝ := Real.exp (-(2 / ε + 2))
  have hneg_exp : -(2 / ε + 2) < 0 := neg_lt_zero.mpr (by positivity)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_lt_one : x < 1 := Real.exp_lt_one_iff.mpr hneg_exp
  have hlog_x : Real.log x = -(2 / ε + 2) := Real.log_exp _
  have hD_x1 : erealBregmanDiv boltzmannShannon1D x 1 < 1 := by
    rw [erealBregmanDiv_boltzmannShannon1D hx_pos zero_lt_one, div_one]
    linarith [Real.mul_log_neg hx_pos hx_lt_one]
  have hD_1x : 2 / ε < erealBregmanDiv boltzmannShannon1D 1 x := by
    rw [erealBregmanDiv_boltzmannShannon1D zero_lt_one hx_pos, one_mul,
      Real.log_div one_ne_zero hx_pos.ne', Real.log_one, zero_sub, hlog_x]; linarith
  have hD_1x_pos : 0 < erealBregmanDiv boltzmannShannon1D 1 x := lt_trans (by positivity) hD_1x
  have hsym := bregmanSymmetryCoeff_mul_le inGamma0_boltzmannShannon1D isLegendre_boltzmannShannon1D
    (by rw [interior_effDom_boltzmannShannon1D]; exact hx_pos)
    (by rw [interior_effDom_boltzmannShannon1D]; exact zero_lt_one)
  have h1 : 1 < ε * erealBregmanDiv boltzmannShannon1D 1 x := by
    calc (1 : ℝ) < ε * (2 / ε) := by rw [mul_div_cancel₀ _ hε.ne']; norm_num
      _ < ε * erealBregmanDiv boltzmannShannon1D 1 x := mul_lt_mul_of_pos_left hD_1x hε
  exact lt_of_mul_lt_mul_right (hsym.trans_lt (hD_x1.trans h1)) hD_1x_pos.le

end SymmetryCoeff

/-! ### Extended Three-Point Relative Smoothness Descent Equivalence -/

section ThreePointDescent

section CompleteSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Extended three-point relative smoothness characterization**: when $f$ is Fréchet
differentiable at every point of $C$, `IsRelSmoothOn ω C L f` holds iff for all $x, y, z \in C$,
$f(x) \le f(y) + \langle \nabla f(z), x - y \rangle + L D_\omega(x, z) - D_f(y, z)$. -/
theorem isRelSmoothOn_iff_three_point_descent {ω f : E → ℝ} {C : Set E} {L : ℝ}
    (hf : ∀ z ∈ C, DifferentiableAt ℝ f z) :
    IsRelSmoothOn ω C L f ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        f x ≤ f y + ⟪gradient f z, x - y⟫_ℝ + L * bregmanDivergence ω x z -
          bregmanDivergence f y z := by
  rw [isRelSmoothOn_iff]
  refine ⟨fun hrel x hx y _ z hz ↦ ?_, fun h3 x hx z hz ↦ ?_⟩
  · have hxz := hrel hx hz
    rw [(hf z hz).hasGradientAt.hasFDerivAt.bregmanDivergence_eq y,
      InnerProductSpace.toDual_apply_apply]
    have hinner : ⟪gradient f z, x - y⟫_ℝ + ⟪gradient f z, y - z⟫_ℝ = ⟪gradient f z, x - z⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    linarith
  · have h := h3 x hx z hz z hz; rwa [bregmanDivergence_self, sub_zero] at h

/-- **Convexity–three-point descent equivalence**: on a convex set $C$ where $\omega$ and $f$ are
Fréchet differentiable, convexity of $L \omega - f$ on $C$ is equivalent to the three-point descent
inequality $f(x) \le f(y) + \langle \nabla f(z), x - y \rangle + L D_\omega(x, z) - D_f(y, z)$ for
all $x, y, z \in C$. -/
theorem convexOn_sub_iff_three_point_descent {ω f : E → ℝ} {C : Set E} {L : ℝ}
    (hC : Convex ℝ C) (hω : ∀ z ∈ C, DifferentiableAt ℝ ω z)
    (hf : ∀ z ∈ C, DifferentiableAt ℝ f z) :
    ConvexOn ℝ C (fun x ↦ L * ω x - f x) ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        f x ≤ f y + ⟪gradient f z, x - y⟫_ℝ + L * bregmanDivergence ω x z -
          bregmanDivergence f y z :=
  (isRelSmoothOn_iff_convexOn_sub hC hω hf).symm.trans (isRelSmoothOn_iff_three_point_descent hf)

/-- **Boundary-inclusive extended three-point descent under `IsRelSmoothOn`**: for $E_{\mathrm{fun}}
\in \Gamma_0(E)$ with $\mathrm{dom}\,h \subseteq \mathrm{dom}\,E_{\mathrm{fun}}$, Fréchet
differentiable on $\mathrm{int}(\mathrm{dom}\,h)$ and $L$-relatively smooth with respect to $h$ on
$\mathrm{int}(\mathrm{dom}\,h)$, every $x \in \mathrm{int}(\mathrm{dom}\,h)$,
$y \in \mathrm{dom}\,h$ (including boundary points), and $z \in \mathrm{int}(\mathrm{dom}\,h)$
satisfy
$(E_{\mathrm{fun}}(x))_{\mathbb{R}} \le (E_{\mathrm{fun}}(y))_{\mathbb{R}} +
\langle \nabla E_{\mathrm{fun}}(z), x - y \rangle + L D_h(x, z)$. -/
theorem ereal_three_point_descent_of_isRelSmoothOn {h E_fun : E → EReal} {L : ℝ}
    (hE_g0 : InGamma0 E_fun) (hdom : {z : E | h z ≠ ⊤} ⊆ {z : E | E_fun z ≠ ⊤})
    (hE_diff : ∀ z ∈ interior {w : E | h w ≠ ⊤}, DifferentiableAt ℝ (fun w ↦ (E_fun w).toReal) z)
    (hrel : IsRelSmoothOn (fun w ↦ (h w).toReal) (interior {w : E | h w ≠ ⊤}) L
      (fun w ↦ (E_fun w).toReal))
    {x y z : E} (hx : x ∈ interior {w : E | h w ≠ ⊤}) (hy : y ∈ {w : E | h w ≠ ⊤})
    (hz : z ∈ interior {w : E | h w ≠ ⊤}) :
    (E_fun x).toReal ≤ (E_fun y).toReal +
      ⟪gradient (fun w ↦ (E_fun w).toReal) z, x - y⟫_ℝ + L * erealBregmanDiv h x z := by
  have hxz : (E_fun x).toReal ≤ (E_fun z).toReal +
      ⟪gradient (fun w ↦ (E_fun w).toReal) z, x - z⟫_ℝ + L * erealBregmanDiv h x z := by
    rw [erealBregmanDiv_def]; exact isRelSmoothOn_iff.mp hrel hx hz
  have hsub_z : gradient (fun w ↦ (E_fun w).toReal) z ∈ subdifferential (innerₗ E) E_fun z :=
    TauCeti.gradient_toReal_mem_subdifferential hE_g0.convex_epigraph hE_g0.ne_bot
      (hdom (interior_subset hz)) (hE_diff z hz)
  have hzy := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub_z (hdom hy)
  rw [innerₗ_apply_apply, real_inner_comm] at hzy
  have hinner : ⟪gradient (fun w ↦ (E_fun w).toReal) z, x - z⟫_ℝ -
      ⟪gradient (fun w ↦ (E_fun w).toReal) z, y - z⟫_ℝ =
      ⟪gradient (fun w ↦ (E_fun w).toReal) z, x - y⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  linarith

/-- Diagonal $y = z$ two-point extended-real descent bound under `IsRelSmoothOn` (valid without
convexity of `E_fun`). -/
theorem ereal_two_point_descent_of_isRelSmoothOn {h E_fun : E → EReal} {L : ℝ}
    (hrel : IsRelSmoothOn (fun w ↦ (h w).toReal) (interior {w : E | h w ≠ ⊤}) L
      (fun w ↦ (E_fun w).toReal))
    {x y : E} (hx : x ∈ interior {w : E | h w ≠ ⊤}) (hy : y ∈ interior {w : E | h w ≠ ⊤}) :
    (E_fun x).toReal ≤ (E_fun y).toReal +
      ⟪gradient (fun w ↦ (E_fun w).toReal) y, x - y⟫_ℝ + L * erealBregmanDiv h x y := by
  rw [erealBregmanDiv_def]; exact isRelSmoothOn_iff.mp hrel hx hy

/-- Euclidean `halfNormSq` two-point quadratic descent bound (valid without convexity of `E_fun`).
-/
theorem ereal_two_point_descent_halfNormSq {E_fun : E → EReal} {L : ℝ}
    (hrel : IsRelSmoothOn (fun w : E ↦ ((VariationalAnalysis.halfNormSq : E → EReal) w).toReal)
      univ L (fun w ↦ (E_fun w).toReal)) (x y : E) :
    (E_fun x).toReal ≤ (E_fun y).toReal +
      ⟪gradient (fun w ↦ (E_fun w).toReal) y, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 := by
  have h := isRelSmoothOn_iff.mp hrel (mem_univ x) (mem_univ y)
  have hbreg : bregmanDivergence
      (fun w : E ↦ ((VariationalAnalysis.halfNormSq : E → EReal) w).toReal) x y =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
    rw [← erealBregmanDiv_def, erealBregmanDiv_halfNormSq]
  rw [hbreg] at h; linarith

/-- Euclidean `halfNormSq` three-point quadratic descent bound for $E_{\mathrm{fun}} \in
\Gamma_0(E)$ finite and differentiable everywhere on $E$. -/
theorem ereal_three_point_descent_halfNormSq {E_fun : E → EReal} {L : ℝ}
    (hE_g0 : InGamma0 E_fun) (hfin : ∀ w : E, E_fun w ≠ ⊤)
    (hE_diff : ∀ z : E, DifferentiableAt ℝ (fun w ↦ (E_fun w).toReal) z)
    (hrel : IsRelSmoothOn (fun w : E ↦ ((VariationalAnalysis.halfNormSq : E → EReal) w).toReal)
      univ L (fun w ↦ (E_fun w).toReal)) (x y z : E) :
    (E_fun x).toReal ≤ (E_fun y).toReal +
      ⟪gradient (fun w ↦ (E_fun w).toReal) z, x - y⟫_ℝ + (L / 2) * ‖x - z‖ ^ 2 := by
  have hint : interior {w : E | (VariationalAnalysis.halfNormSq : E → EReal) w ≠ ⊤} = univ := by
    rw [eq_univ_of_forall (s := {w : E | (VariationalAnalysis.halfNormSq : E → EReal) w ≠ ⊤})
      VariationalAnalysis.halfNormSq_ne_top, interior_univ]
  have h := ereal_three_point_descent_of_isRelSmoothOn hE_g0 (fun w _ ↦ hfin w)
    (fun w _ ↦ hE_diff w) (by rwa [hint]) (hint.symm ▸ mem_univ x)
    (VariationalAnalysis.halfNormSq_ne_top y) (hint.symm ▸ mem_univ z)
  rw [erealBregmanDiv_halfNormSq] at h; linarith

end CompleteSpace

section FiniteDimDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Boundary-inclusive extended three-point descent for Legendre kernels under the Lipschitz-like
convexity condition**: if $h \in \Gamma_0(E)$ is Legendre, $E_{\mathrm{fun}} \in \Gamma_0(E)$ has
$\mathrm{dom}\,h \subseteq \mathrm{dom}\,E_{\mathrm{fun}}$ and is differentiable on
$\mathrm{int}(\mathrm{dom}\,h)$, and $L h - E_{\mathrm{fun}}$ is convex on
$\mathrm{int}(\mathrm{dom}\,h)$, then for all $x \in \mathrm{int}(\mathrm{dom}\,h)$,
$y \in \mathrm{dom}\,h$, and $z \in \mathrm{int}(\mathrm{dom}\,h)$,
$(E_{\mathrm{fun}}(x))_{\mathbb{R}} \le (E_{\mathrm{fun}}(y))_{\mathbb{R}} +
\langle \nabla E_{\mathrm{fun}}(z), x - y \rangle + L D_h(x, z)$. -/
theorem ereal_three_point_descent_of_convex {h E_fun : E → EReal} {L : ℝ}
    (h_g0 : InGamma0 h) (h_leg : IsLegendre h) (hE_g0 : InGamma0 E_fun)
    (hdom : {z : E | h z ≠ ⊤} ⊆ {z : E | E_fun z ≠ ⊤})
    (hE_diff : ∀ z ∈ interior {w : E | h w ≠ ⊤}, DifferentiableAt ℝ (fun w ↦ (E_fun w).toReal) z)
    (hLC : ConvexOn ℝ (interior {w : E | h w ≠ ⊤}) (fun w ↦ L * (h w).toReal - (E_fun w).toReal))
    {x y z : E} (hx : x ∈ interior {w : E | h w ≠ ⊤}) (hy : y ∈ {w : E | h w ≠ ⊤})
    (hz : z ∈ interior {w : E | h w ≠ ⊤}) :
    (E_fun x).toReal ≤ (E_fun y).toReal +
      ⟪gradient (fun w ↦ (E_fun w).toReal) z, x - y⟫_ℝ + L * erealBregmanDiv h x z := by
  have hrel : IsRelSmoothOn (fun w ↦ (h w).toReal) (interior {w : E | h w ≠ ⊤}) L
      (fun w ↦ (E_fun w).toReal) :=
    (isRelSmoothOn_iff_convexOn_sub (TauCeti.convex_setOf_ne_top h_g0.convex_epigraph).interior
      (differentiableAt_toReal_of_isLegendre h_g0 h_leg) hE_diff).mpr hLC
  exact ereal_three_point_descent_of_isRelSmoothOn hE_g0 hdom hE_diff hrel hx hy hz

/-- Diagonal $y = z$ descent bound under convexity of $L h - E_{\mathrm{fun}}$ on
$\mathrm{int}(\mathrm{dom}\,h)$ for a Legendre kernel $h$ (without convexity of $E_{\mathrm{fun}}$).
-/
theorem ereal_two_point_descent_of_convexOn_sub {h E_fun : E → EReal} {L : ℝ}
    (h_g0 : InGamma0 h) (h_leg : IsLegendre h)
    (hE_diff : ∀ z ∈ interior {w : E | h w ≠ ⊤}, DifferentiableAt ℝ (fun w ↦ (E_fun w).toReal) z)
    (hLC : ConvexOn ℝ (interior {w : E | h w ≠ ⊤}) (fun w ↦ L * (h w).toReal - (E_fun w).toReal))
    {x y : E} (hx : x ∈ interior {w : E | h w ≠ ⊤}) (hy : y ∈ interior {w : E | h w ≠ ⊤}) :
    (E_fun x).toReal ≤ (E_fun y).toReal +
      ⟪gradient (fun w ↦ (E_fun w).toReal) y, x - y⟫_ℝ + L * erealBregmanDiv h x y := by
  have hrel : IsRelSmoothOn (fun w ↦ (h w).toReal) (interior {w : E | h w ≠ ⊤}) L
      (fun w ↦ (E_fun w).toReal) :=
    (isRelSmoothOn_iff_convexOn_sub (TauCeti.convex_setOf_ne_top h_g0.convex_epigraph).interior
      (differentiableAt_toReal_of_isLegendre h_g0 h_leg) hE_diff).mpr hLC
  exact ereal_two_point_descent_of_isRelSmoothOn hrel hx hy
end FiniteDimDescent
end ThreePointDescent

/-! ### Relative-Interior vs Topological-Interior Subdifferential Counterexample and Witnesses -/

section CounterexampleAndWitnesses

/-- Line-restricted quadratic functional on `EuclideanSpace ℝ (Fin 2)`:
$\phi(x_0, x_1) = \frac{1}{2} x_0^2$ when $x_1 = 0$ and $\top$ when $x_1 \ne 0$. -/
@[expose] noncomputable def lineQuad2D : EuclideanSpace ℝ (Fin 2) → EReal :=
  fun x ↦ if x 1 = 0 then (((1 / 2 : ℝ) * (x 0) ^ 2 : ℝ) : EReal) else ⊤

theorem lineQuad2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    lineQuad2D x = if x 1 = 0 then (((1 / 2 : ℝ) * (x 0) ^ 2 : ℝ) : EReal) else ⊤ := rfl

theorem lineQuad2D_of_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    lineQuad2D x = (((1 / 2 : ℝ) * (x 0) ^ 2 : ℝ) : EReal) := ite_eq_left hx

theorem lineQuad2D_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) :
    lineQuad2D x = ⊤ := ite_eq_right hx

@[simp, grind =] theorem lineQuad2D_zero : lineQuad2D 0 = 0 := by simp [lineQuad2D_def]

private lemma lineQuad2D_ne_bot (x : EuclideanSpace ℝ (Fin 2)) : lineQuad2D x ≠ ⊥ := by
  by_cases hx : x 1 = 0
  · rw [lineQuad2D_of_eq_zero hx]; exact EReal.coe_ne_bot _
  · rw [lineQuad2D_of_ne_zero hx]; exact top_ne_bot

theorem effDom_lineQuad2D :
    {z : EuclideanSpace ℝ (Fin 2) | lineQuad2D z ≠ ⊤} = {z | z 1 = 0} := by
  ext z; refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
  · by_contra hne; exact h (lineQuad2D_of_ne_zero hne)
  · change lineQuad2D z ≠ ⊤; rw [lineQuad2D_of_eq_zero hz]; exact EReal.coe_ne_top _

private def lineAxisSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {z | z 1 = 0}
  add_mem' {a b} ha hb := by
    have ha' : a 1 = 0 := ha; have hb' : b 1 = 0 := hb
    change (a + b) 1 = 0; simp [ha', hb']
  zero_mem' := by change (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0; simp
  smul_mem' c {a} ha := by
    have ha' : a 1 = 0 := ha; change (c • a) 1 = 0; simp [ha']

/-- `lineQuad2D` belongs to $\Gamma_0(\mathbb{R}^2)$. -/
theorem inGamma0_lineQuad2D : InGamma0 lineQuad2D := by
  have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hcont1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hconv : ConvexOn ℝ {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0}
      (fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2) := by
    refine ⟨lineAxisSubspace.convex, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a = 1 - b := by linarith
    have hdiff : a * ((1 / 2 : ℝ) * (x 0) ^ 2) + b * ((1 / 2 : ℝ) * (y 0) ^ 2) -
        (1 / 2 : ℝ) * (a * x 0 + b * y 0) ^ 2 =
        (1 / 2 : ℝ) * a * b * (x 0 - y 0) ^ 2 := by subst h1; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
  exact ⟨⟨lineQuad2D_ne_bot, 0, by simp⟩,
    lsc_ite_of_isClosed (s := {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0})
      (isClosed_eq hcont1 continuous_const) (continuous_const.mul (hcont0.pow 2)),
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv⟩

/-- The relative interior of $\mathrm{dom}(\text{`lineQuad2D`})$ equals the horizontal axis
$\{z \in \mathbb{R}^2 : z_1 = 0\}$. -/
theorem intrinsicInterior_effDom_lineQuad2D :
    intrinsicInterior ℝ {z : EuclideanSpace ℝ (Fin 2) | lineQuad2D z ≠ ⊤} =
      {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} := by
  rw [effDom_lineQuad2D]
  refine Subset.antisymm intrinsicInterior_subset fun x hx ↦ mem_intrinsicInterior.mpr ?_
  have hle : affineSpan ℝ ({z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} :
      Set (EuclideanSpace ℝ (Fin 2))) ≤ lineAxisSubspace.toAffineSubspace :=
    affineSpan_le.mpr fun _ hz ↦ hz
  have hpre : ((↑) ⁻¹' ({z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} :
      Set (EuclideanSpace ℝ (Fin 2))) :
      Set (affineSpan ℝ ({z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} :
        Set (EuclideanSpace ℝ (Fin 2))))) = univ :=
    eq_univ_of_forall fun y ↦ hle y.2
  exact ⟨⟨x, subset_affineSpan ℝ _ hx⟩, by rw [hpre, interior_univ]; exact mem_univ _, rfl⟩

/-- The relative interior of $\mathrm{dom}(\text{`lineQuad2D`})$ is nonempty. -/
theorem nonempty_intrinsicInterior_effDom_lineQuad2D :
    (intrinsicInterior ℝ {z : EuclideanSpace ℝ (Fin 2) | lineQuad2D z ≠ ⊤}).Nonempty := by
  rw [intrinsicInterior_effDom_lineQuad2D]; exact ⟨0, by simp⟩

/-- The topological interior of $\mathrm{dom}(\text{`lineQuad2D`})$ in $\mathbb{R}^2$ is empty. -/
theorem interior_effDom_lineQuad2D_eq_empty :
    interior {z : EuclideanSpace ℝ (Fin 2) | lineQuad2D z ≠ ⊤} = ∅ := by
  rw [effDom_lineQuad2D]
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp [e₁]
  set y : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • e₁
  have hy_ball : y ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, show y - x = (r / 2) • e₁ by simp [y], norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), he₁_norm, mul_one]; linarith
  have hy1 : y 1 = 0 := interior_subset (hball hy_ball)
  have hx1 : x 1 = 0 := interior_subset hx
  have hy1_val : y 1 = r / 2 := by simp [y, e₁, hx1]
  linarith

/-- `lineQuad2D` is not essentially smooth (because $\mathrm{int}(\mathrm{dom}\,\phi) = \varnothing$
and its subdifferential is multi-valued). -/
theorem not_isEssentiallySmooth_lineQuad2D : ¬ IsEssentiallySmooth lineQuad2D := fun h ↦ by
  obtain ⟨x, hx⟩ := h.nonempty_interior_effDom
  rw [interior_effDom_lineQuad2D_eq_empty] at hx; exact hx

/-- `lineQuad2D` is not of Legendre type. -/
theorem not_isLegendre_lineQuad2D : ¬ IsLegendre lineQuad2D := fun h ↦
  not_isEssentiallySmooth_lineQuad2D h.isEssentiallySmooth

/-- At every point $x$ on the horizontal axis ($x_1 = 0$) and for every $t \in \mathbb{R}$,
$(x_0, t)$ belongs to $\partial(\text{`lineQuad2D`})(x)$. -/
theorem mem_subdifferential_lineQuad2D {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (t : ℝ) :
    WithLp.toLp 2 ![x 0, t] ∈
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) lineQuad2D x := by
  have heq : lineQuad2D = fun z : EuclideanSpace ℝ (Fin 2) ↦
      if z ∈ ({w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} : Set (EuclideanSpace ℝ (Fin 2))) then
        (((1 / 2 : ℝ) * (z 0) ^ 2 : ℝ) : EReal)
      else ⊤ := rfl
  rw [heq, TauCeti.mem_subdifferential_ite_iff (innerₗ _) hx]
  intro z hz
  have hz1 : z 1 = 0 := hz
  have hin : innerₗ (EuclideanSpace ℝ (Fin 2)) (z - x) (WithLp.toLp 2 ![x 0, t]) =
      (z 0 - x 0) * x 0 := by
    rw [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [hz1, hx, mul_comm]
  rw [hin]; nlinarith [sq_nonneg (z 0 - x 0)]

/-- At every point $x$ on the horizontal axis ($x_1 = 0$), the convex subdifferential
$\partial(\text{`lineQuad2D`})(x)$ is infinite. -/
theorem infinite_subdifferential_lineQuad2D {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    (subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) lineQuad2D x).Infinite := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![x 0, t]
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simpa [f] using h1
  exact (Set.infinite_range_of_injective hf_inj).mono
    (by rintro _ ⟨t, rfl⟩; exact mem_subdifferential_lineQuad2D hx t)

/-- Positive `[Nontrivial]` witness for `subgradBregman` and `erealSymmBregmanDiv`: on any
nontrivial real inner product space, `halfNormSq` achieves strictly positive subgradient and
symmetrized Bregman divergences. -/
theorem exists_subgradBregman_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ x y : E, 0 < subgradBregman (VariationalAnalysis.halfNormSq : E → EReal) y x y ∧
      0 < erealSymmBregmanDiv (VariationalAnalysis.halfNormSq : E → EReal) x y x y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  refine ⟨v, 0, ?_, ?_⟩
  · rw [subgradBregman_halfNormSq, sub_zero]; positivity
  · rw [erealSymmBregmanDiv_eq_inner, sub_zero, real_inner_self_eq_norm_sq]; exact hpos

/-- Negative separation witness for `subgradBregman`: when $p \notin \partial R(y)$,
$D_R^p(x, y)$ can be strictly negative ($R(z) = |z|$ on $\mathbb{R}$, $p = 2 \notin
\partial|\cdot|(0)$). -/
theorem exists_subgradBregman_neg :
    ∃ (R : ℝ → EReal) (p x y : ℝ), InGamma0 R ∧ subgradBregman R p x y < 0 := by
  refine ⟨fun z : ℝ ↦ ((|z| : ℝ) : EReal), 2, 1, 0, ?_, ?_⟩
  · refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (EReal.continuous_coe_iff.mpr continuous_abs).lowerSemicontinuous, ?_⟩
    intro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      EReal.coe_le_coe_iff] at hx hy ⊢
    have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
      calc
        |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  · rw [subgradBregman_def]
    simp only [EReal.toReal_coe, abs_one, abs_zero, sub_zero, RCLike.inner_apply, conj_trivial]
    norm_num
end CounterexampleAndWitnesses
end PaperLib.Optimization
