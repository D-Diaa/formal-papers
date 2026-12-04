module

public import PaperLib.Optimization.FirstOrder.ConditionalGradient.SimplexBall
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Dimensional Convex Strong Lagrangian Duality under Intrinsic Slater

Weak and strong Lagrangian duality for finite-dimensional convex optimization problems with
convex inequality constraints and affine equality constraints over an arbitrary convex domain
`X : Set E` satisfying an intrinsic Slater constraint qualification:
$$\inf_{x \in X} \{ f(x) \mid g_i(x) \le 0,\ h_j(x) = 0 \}
  = \sup_{\lambda \ge 0,\; \mu} \inf_{x \in X}
    \Bigl( f(x) + \sum_{i} \lambda_i g_i(x) + \sum_{j} \mu_j h_j(x) \Bigr),$$
with dual attainment whenever the primal optimal value is finite and a feasible point lies in
the intrinsic (relative) interior `intrinsicInterior ℝ X` with strict inequality feasibility
(Slater 1950; Geiger–Kanzow 2002, Theorem 6.13; Boyd–Vandenberghe 2004, §5.2–5.3).

## Main declarations

- **Feasibility, Lagrangian, intrinsic Slater, and weak duality**:
  `Optimization.convexProgramFeasible`, `Optimization.convexProgramFeasible_def`,
  `Optimization.mem_convexProgramFeasible_iff`, `Optimization.convex_convexProgramFeasible`,
  `Optimization.convexProgramLagrangian`, `Optimization.convexProgramLagrangian_def`,
  `Optimization.convexProgramLagrangian_apply`,
  `Optimization.convexProgramLagrangian_le_of_feasible`,
  `Optimization.le_of_forall_le_convexProgramLagrangian`,
  `Optimization.convexProgram_weak_duality`, `Optimization.convexProgram_weak_duality_ereal`,
  `Optimization.HasIntrinsicSlater`, `Optimization.hasIntrinsicSlater_def`,
  `Optimization.hasIntrinsicSlater_iff`, `Optimization.HasIntrinsicSlater.nonempty_domain`,
  `Optimization.HasIntrinsicSlater.nonempty_feasible`.
- **Strong duality and dual attainment under intrinsic Slater**:
  `Optimization.exists_dual_eq_sInf_of_intrinsicSlater`,
  `Optimization.HasIntrinsicSlater.exists_dual_eq_sInf`,
  `Optimization.sInf_eq_sSup_sInf_lagrangian_of_intrinsicSlater`,
  `Optimization.sInf_eq_sSup_dual_values_of_intrinsicSlater`,
  `Optimization.sInf_eq_iSup_iInf_ereal_of_intrinsicSlater`,
  `Optimization.exists_saddle_of_isMin_of_intrinsicSlater`.
- **Product and simplex specializations (`V → ℝ`)**:
  `Optimization.pi_intrinsicInterior_subset`,
  `Optimization.exists_dual_eq_sInf_of_intrinsicSlater_pi`,
  `Optimization.sInf_eq_sSup_sInf_lagrangian_of_intrinsicSlater_pi`,
  `Optimization.sInf_eq_iSup_iInf_ereal_of_intrinsicSlater_pi`,
  `Optimization.mem_intrinsicInterior_unitSimplex_of_pos`,
  `Optimization.intrinsicInterior_unitSimplex_eq`,
  `Optimization.exists_dual_eq_sInf_unitSimplex`,
  `Optimization.sInf_eq_sSup_sInf_lagrangian_unitSimplex`,
  `Optimization.sInf_eq_iSup_iInf_ereal_unitSimplex`,
  `Optimization.piUnitSimplex`, `Optimization.piUnitSimplex_def`,
  `Optimization.mem_piUnitSimplex_iff`, `Optimization.convex_piUnitSimplex`,
  `Optimization.strictPos_mem_intrinsicInterior_piUnitSimplex`,
  `Optimization.exists_dual_eq_sInf_piUnitSimplex`,
  `Optimization.sInf_eq_sSup_sInf_lagrangian_piUnitSimplex`,
  `Optimization.sInf_eq_iSup_iInf_ereal_piUnitSimplex`.
- **Concrete `Fin 2 → ℝ` and sharpness witnesses**:
  `Optimization.exists_intrinsicSlater_unitSimplex_witness_fin2`,
  `Optimization.exists_intrinsicSlater_affineSlice_eq_witness_fin2`,
  `Optimization.exists_dualityGap_without_intrinsicSlater_fin2`.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Optimization

open PaperLib.Optimization

universe u u' v w

/-! ### 1. Feasible Set, Lagrangian, Intrinsic Slater, and Weak Duality -/

section FeasibleAndLagrangian

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {ι₁ : Type v} {ι₂ : Type w}

/-- Feasible set `{x ∈ X | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}` of a convex program on `X`
with inequality constraints `g` and affine equality constraints `h`. -/
@[expose] def convexProgramFeasible (X : Set E) (g : ι₁ → E → ℝ) (h : ι₂ → E →ᵃ[ℝ] ℝ) :
    Set E :=
  {x ∈ X | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}

/-- Definitional unfolding of `Optimization.convexProgramFeasible`. -/
theorem convexProgramFeasible_def (X : Set E) (g : ι₁ → E → ℝ) (h : ι₂ → E →ᵃ[ℝ] ℝ) :
    convexProgramFeasible X g h = {x ∈ X | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)} := rfl

/-- Membership characterization of `Optimization.convexProgramFeasible`. -/
@[simp, grind =]
theorem mem_convexProgramFeasible_iff {X : Set E} {g : ι₁ → E → ℝ} {h : ι₂ → E →ᵃ[ℝ] ℝ}
    {x : E} :
    x ∈ convexProgramFeasible X g h ↔ x ∈ X ∧ (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0) :=
  Iff.rfl

/-- Convexity of `convexProgramFeasible X g h` when `X` is convex and each `g i` is convex on
`X`. -/
theorem convex_convexProgramFeasible {X : Set E} {g : ι₁ → E → ℝ} {h : ι₂ → E →ᵃ[ℝ] ℝ}
    (hX : Convex ℝ X) (hg : ∀ i, ConvexOn ℝ X (g i)) :
    Convex ℝ (convexProgramFeasible X g h) := by
  rintro x ⟨hxX, hxg, hxh⟩ y ⟨hyX, hyg, hyh⟩ a b ha hb hab
  refine ⟨hX hxX hyX ha hb hab, fun i ↦ ?_, fun j ↦ ?_⟩
  · calc g i (a • x + b • y) ≤ a * g i x + b * g i y := (hg i).2 hxX hyX ha hb hab
      _ ≤ a * 0 + b * 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (hxg i) ha) (mul_le_mul_of_nonneg_left (hyg i) hb)
      _ = 0 := by ring
  · have hline : a • x + b • y = AffineMap.lineMap x y b := by
      rw [AffineMap.lineMap_apply_module, show a = 1 - b by linarith]
    rw [hline, AffineMap.apply_lineMap, hxh j, hyh j]
    simp

/-- Lagrangian `f x + ∑ i, lam i * g i x + ∑ j, mu j * h j x` of the convex program. -/
@[expose] def convexProgramLagrangian [Fintype ι₁] [Fintype ι₂] (f : E → ℝ) (g : ι₁ → E → ℝ)
    (h : ι₂ → E →ᵃ[ℝ] ℝ) (x : E) (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) : ℝ :=
  f x + ∑ i, lam i * g i x + ∑ j, mu j * h j x

/-- Definitional unfolding of `Optimization.convexProgramLagrangian`. -/
theorem convexProgramLagrangian_def [Fintype ι₁] [Fintype ι₂] (f : E → ℝ) (g : ι₁ → E → ℝ)
    (h : ι₂ → E →ᵃ[ℝ] ℝ) :
    convexProgramLagrangian f g h =
      fun x lam mu ↦ f x + ∑ i, lam i * g i x + ∑ j, mu j * h j x := rfl

/-- Pointwise evaluation of `Optimization.convexProgramLagrangian`. -/
@[simp, grind =]
theorem convexProgramLagrangian_apply [Fintype ι₁] [Fintype ι₂] (f : E → ℝ) (g : ι₁ → E → ℝ)
    (h : ι₂ → E →ᵃ[ℝ] ℝ) (x : E) (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) :
    convexProgramLagrangian f g h x lam mu = f x + ∑ i, lam i * g i x + ∑ j, mu j * h j x := rfl

section WeakDuality

variable [Fintype ι₁] [Fintype ι₂] {X : Set E} {f : E → ℝ} {g : ι₁ → E → ℝ}
  {h : ι₂ → E →ᵃ[ℝ] ℝ}

/-- Pointwise weak duality: at any feasible `x` and `lam ≥ 0`, the Lagrangian is at most `f x`. -/
theorem convexProgramLagrangian_le_of_feasible {x : E} {lam : ι₁ → ℝ} (mu : ι₂ → ℝ)
    (hx : x ∈ convexProgramFeasible X g h) (hlam : ∀ i, 0 ≤ lam i) :
    convexProgramLagrangian f g h x lam mu ≤ f x := by
  have hsum_g : ∑ i, lam i * g i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (hx.2.1 i)
  have hsum_h : ∑ j, mu j * h j x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hx.2.2 j, mul_zero]
  rw [convexProgramLagrangian_apply, hsum_h, add_zero]
  linarith

/-- Any lower bound `v ≤ convexProgramLagrangian f g h · lam mu` on `X` with `lam ≥ 0` bounds
every feasible objective value `f x` from below. -/
theorem le_of_forall_le_convexProgramLagrangian {x : E} {lam : ι₁ → ℝ} {mu : ι₂ → ℝ} {v : ℝ}
    (hx : x ∈ convexProgramFeasible X g h) (hlam : ∀ i, 0 ≤ lam i)
    (hv : ∀ y ∈ X, v ≤ convexProgramLagrangian f g h y lam mu) : v ≤ f x :=
  (hv x hx.1).trans (convexProgramLagrangian_le_of_feasible mu hx hlam)

/-- **Weak Lagrangian duality**: when the feasible set is nonempty and the Lagrangian is bounded
below on `X` for `(lam, mu)` with `lam ≥ 0`, the dual infimum on `X` is at most the primal
infimum on `convexProgramFeasible X g h`. -/
theorem convexProgram_weak_duality {lam : ι₁ → ℝ} {mu : ι₂ → ℝ}
    (hne : (convexProgramFeasible X g h).Nonempty) (hlam : ∀ i, 0 ≤ lam i)
    (hbdd_L : BddBelow ((fun y ↦ convexProgramLagrangian f g h y lam mu) '' X)) :
    sInf ((fun y ↦ convexProgramLagrangian f g h y lam mu) '' X) ≤
      sInf (f '' convexProgramFeasible X g h) := by
  refine le_csInf (hne.image f) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hbdd_L (mem_image_of_mem _ hx.1)).trans
    (convexProgramLagrangian_le_of_feasible mu hx hlam)

/-- **Extended-real weak duality**: unconditionally without `BddBelow` or nonemptiness hypotheses,
the `EReal` infimum of the Lagrangian over `X` for `lam ≥ 0` is at most the `EReal` infimum of
`f` over `convexProgramFeasible X g h`. -/
theorem convexProgram_weak_duality_ereal (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    (⨅ x : X, (convexProgramLagrangian f g h x.1 lam mu : EReal)) ≤
      ⨅ x : convexProgramFeasible X g h, (f x.1 : EReal) := by
  refine le_iInf fun x ↦ ?_
  calc (⨅ y : X, (convexProgramLagrangian f g h y.1 lam mu : EReal))
      ≤ (convexProgramLagrangian f g h x.1 lam mu : EReal) :=
        iInf_le (fun y : X ↦ (convexProgramLagrangian f g h y.1 lam mu : EReal)) ⟨x.1, x.2.1⟩
    _ ≤ (f x.1 : EReal) := EReal.coe_le_coe (convexProgramLagrangian_le_of_feasible mu x.2 hlam)

end WeakDuality

end FeasibleAndLagrangian

section IntrinsicSlaterDef

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι₁ : Type v} {ι₂ : Type w}

/-- Intrinsic Slater's constraint qualification for the convex program on `X` with inequalities
`g` and affine equalities `h`: there exists `xHat ∈ intrinsicInterior ℝ X` satisfying
`g i xHat < 0` for all `i` and `h j xHat = 0` for all `j`. -/
def HasIntrinsicSlater (X : Set E) (g : ι₁ → E → ℝ) (h : ι₂ → E →ᵃ[ℝ] ℝ) : Prop :=
  ∃ xHat ∈ intrinsicInterior ℝ X, (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0)

/-- Definitional unfolding of `Optimization.HasIntrinsicSlater`. -/
theorem hasIntrinsicSlater_def (X : Set E) (g : ι₁ → E → ℝ) (h : ι₂ → E →ᵃ[ℝ] ℝ) :
    HasIntrinsicSlater X g h =
      (∃ xHat ∈ intrinsicInterior ℝ X, (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0)) :=
  propext Iff.rfl

/-- Unfolding equivalence for `Optimization.HasIntrinsicSlater`. -/
theorem hasIntrinsicSlater_iff {X : Set E} {g : ι₁ → E → ℝ} {h : ι₂ → E →ᵃ[ℝ] ℝ} :
    HasIntrinsicSlater X g h ↔
      ∃ xHat ∈ intrinsicInterior ℝ X, (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0) :=
  Iff.rfl

/-- Intrinsic Slater implies the domain `X` is nonempty. -/
theorem HasIntrinsicSlater.nonempty_domain {X : Set E} {g : ι₁ → E → ℝ} {h : ι₂ → E →ᵃ[ℝ] ℝ}
    (hs : HasIntrinsicSlater X g h) : X.Nonempty := by
  obtain ⟨xHat, hxHat, -, -⟩ := hs
  exact ⟨xHat, intrinsicInterior_subset hxHat⟩

/-- Intrinsic Slater implies the feasible set `convexProgramFeasible X g h` is nonempty. -/
theorem HasIntrinsicSlater.nonempty_feasible {X : Set E} {g : ι₁ → E → ℝ} {h : ι₂ → E →ᵃ[ℝ] ℝ}
    (hs : HasIntrinsicSlater X g h) : (convexProgramFeasible X g h).Nonempty := by
  obtain ⟨xHat, hxHat, hg, hh⟩ := hs
  exact ⟨xHat, intrinsicInterior_subset hxHat, fun i ↦ (hg i).le, hh⟩

end IntrinsicSlaterDef

/-! ### 2. Strong Duality and Dual Attainment under Intrinsic Slater -/

section StrongDuality

private lemma convex_combo_lt_real {a₁ b₁ a₂ b₂ α β : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) : α * a₁ + β * a₂ < α * b₁ + β * b₂ := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [zero_add] at hαβ; subst hαβ; linarith
  · nlinarith [mul_lt_mul_of_pos_left h₁ hα_pos, mul_le_mul_of_nonneg_left h₂.le hβ]

private lemma nonneg_of_pos_mul_add_const {a c : ℝ} (h : ∀ t > 0, 0 < a * t + c) : 0 ≤ a := by
  by_contra! ha
  set t : ℝ := (|c| + 1) / (-a)
  have ht : 0 < t := div_pos (by positivity) (neg_pos.2 ha)
  have hp := h t ht
  have hm : a * t = -(|c| + 1) := by
    dsimp only [t]
    have hdiv : a / (-a) = -1 := by rw [div_neg, div_self ha.ne]
    calc a * ((|c| + 1) / (-a)) = (a / (-a)) * (|c| + 1) := by ring
      _ = -(|c| + 1) := by rw [hdiv]; ring
  have hc : c ≤ |c| := le_abs_self c
  linarith

private lemma nonneg_of_affine_param_pos {A₀ B₀ C₀ : ℝ}
    (h : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, 0 < A₀ + θ * B₀ + ε * C₀) : 0 ≤ A₀ := by
  by_contra! hA
  set θ : ℝ := min (1 / 2) ((-A₀) / (4 * (|B₀| + 1)))
  set ε : ℝ := (-A₀) / (4 * (|C₀| + 1))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hθ_lt : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have hpos := h θ ⟨hθ_pos, hθ_lt⟩ ε hε_pos
  have hθ_le : θ ≤ (-A₀) / (4 * (|B₀| + 1)) := min_le_right _ _
  have _hB1 : 0 < |B₀| + 1 := by positivity
  have _hC1 : 0 < |C₀| + 1 := by positivity
  have hθB : θ * |B₀| ≤ (-A₀) / 4 := by
    calc θ * |B₀| ≤ ((-A₀) / (4 * (|B₀| + 1))) * |B₀| :=
          mul_le_mul_of_nonneg_right hθ_le (abs_nonneg B₀)
      _ ≤ ((-A₀) / (4 * (|B₀| + 1))) * (|B₀| + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
            (div_nonneg (by linarith) (by positivity))
      _ = (-A₀) / 4 := by field_simp
  have hεC : ε * |C₀| ≤ (-A₀) / 4 := by
    calc ε * |C₀| ≤ ε * (|C₀| + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
            hε_pos.le
      _ = (-A₀) / 4 := by dsimp only [ε]; field_simp
  have h1 : θ * B₀ ≤ θ * |B₀| := mul_le_mul_of_nonneg_left (le_abs_self B₀) hθ_pos.le
  have h2 : ε * C₀ ≤ ε * |C₀| := mul_le_mul_of_nonneg_left (le_abs_self C₀) hε_pos.le
  linarith

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι₁ : Type v} {ι₂ : Type w} [Fintype ι₁] [Fintype ι₂]
  {X : Set E} {f : E → ℝ} {g : ι₁ → E → ℝ} {h : ι₂ → E →ᵃ[ℝ] ℝ}

/-- **Finite-dimensional convex strong duality and dual attainment under intrinsic Slater**
(Slater 1950; Geiger–Kanzow 2002, Theorem 6.13; Boyd–Vandenberghe 2004, §5.2–5.3):
if `X` is nonempty and convex, `f` and each `g i` are convex on `X`, `h j` are affine,
there exists an intrinsic Slater point `xHat ∈ intrinsicInterior ℝ X` with `g i xHat < 0` and
`h j xHat = 0`, and the primal optimal value `p* := sInf (f '' convexProgramFeasible X g h)`
is finite (`BddBelow`), then there exist dual multipliers `(lam, mu)` with `lam ≥ 0` attaining
`sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X) = p*`. -/
theorem exists_dual_eq_sInf_of_intrinsicSlater
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i))
    (hSlater : ∃ xHat ∈ intrinsicInterior ℝ X, (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible X g h)) :
    ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
      (∀ x ∈ X, sInf (f '' convexProgramFeasible X g h) ≤
        convexProgramLagrangian f g h x lam mu) ∧
      sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X) =
        sInf (f '' convexProgramFeasible X g h) := by
  classical
  obtain ⟨xHat, hxHat_int, hxHat_neg, hxHat_eq⟩ := hSlater
  have hxHat_X : xHat ∈ X := intrinsicInterior_subset hxHat_int
  have hxHat_feas : xHat ∈ convexProgramFeasible X g h :=
    ⟨hxHat_X, fun i ↦ (hxHat_neg i).le, hxHat_eq⟩
  set pStar : ℝ := sInf (f '' convexProgramFeasible X g h)
  let S_aff : AffineSubspace ℝ E := affineSpan ℝ X
  let xHatA : S_aff := ⟨xHat, subset_affineSpan ℝ X hxHat_X⟩
  have : Nonempty S_aff := ⟨xHatA⟩
  let W : Submodule ℝ E := S_aff.direction
  let φ : W ≃ᵃⁱ[ℝ] S_aff := AffineIsometryEquiv.vaddConst ℝ xHatA
  let affW : W →ᵃ[ℝ] E := S_aff.subtype.comp φ.toAffineEquiv.toAffineMap
  have haffW_apply : ∀ w : W, affW w = (w : E) + xHat := fun w ↦ by
    change ((φ w : S_aff) : E) = (w : E) + xHat
    change ((((w : W) +ᵥ xHatA : S_aff) : E)) = (w : E) + xHat
    rw [AffineSubspace.coe_vadd]
    rfl
  let X_W : Set W := affW ⁻¹' X
  have hX_W_conv : Convex ℝ X_W := hX_conv.affine_preimage affW
  have h0_int : (0 : W) ∈ interior X_W := by
    rw [mem_intrinsicInterior] at hxHat_int
    obtain ⟨yA, hyA_int, hyA_eq⟩ := hxHat_int
    have hyA_mk : yA = xHatA := Subtype.ext hyA_eq
    subst hyA_mk
    have hpre : X_W = φ.toHomeomorph ⁻¹' ((Subtype.val : S_aff → E) ⁻¹' X) := rfl
    rw [hpre, ← φ.toHomeomorph.preimage_interior]
    change φ 0 ∈ interior ((Subtype.val : S_aff → E) ⁻¹' X)
    have hφ0 : φ 0 = xHatA := by simp [φ]
    rwa [hφ0]
  let f_W : W → ℝ := f ∘ affW
  let g_W : ι₁ → W → ℝ := fun i ↦ g i ∘ affW
  have hf_W_conv : ConvexOn ℝ X_W f_W := hf.comp_affineMap affW
  have hg_W_conv : ∀ i, ConvexOn ℝ X_W (g_W i) := fun i ↦ (hg i).comp_affineMap affW
  have hf_W_cont : ContinuousOn f_W (interior X_W) := hf_W_conv.continuousOn_interior
  have hg_W_cont : ∀ i, ContinuousOn (g_W i) (interior X_W) :=
    fun i ↦ (hg_W_conv i).continuousOn_interior
  let H_lin : W →ₗ[ℝ] (ι₂ → ℝ) :=
    LinearMap.pi fun j ↦ (h j).linear.comp W.subtype
  let H : W →L[ℝ] (ι₂ → ℝ) := H_lin.toContinuousLinearMap
  have hH_apply : ∀ w : W, ∀ j : ι₂, H w j = h j (affW w) := fun w j ↦ by
    change (h j).linear (w : E) = h j (affW w)
    rw [haffW_apply w, show (w : E) + xHat = (w : E) +ᵥ xHat from rfl,
      AffineMap.map_vadd, hxHat_eq j, vadd_eq_add, add_zero]
  let R : Submodule ℝ (ι₂ → ℝ) := LinearMap.range H.toLinearMap
  let H_R : W →L[ℝ] R := H.rangeRestrict
  have hH_R_surj : H_R.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    obtain ⟨w, hw⟩ := r.2
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨S, hHS⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective H_R hH_R_surj
  have hHRS : ∀ r : R, H_R (S r) = r := fun r ↦ DFunLike.congr_fun hHS r
  let B : Set ((ℝ × (ι₁ → ℝ)) × R) :=
    {p | ∃ y ∈ interior X_W,
      f_W y < pStar + p.1.1 ∧ (∀ i, g_W i y < p.1.2 i) ∧ H_R y = p.2}
  let p₀ : (ℝ × (ι₁ → ℝ)) × R := ((f xHat - pStar + 1, 0), 0)
  have hp₀_mem : p₀ ∈ B := by
    refine ⟨0, h0_int, ?_, fun i ↦ ?_, map_zero H_R⟩
    · change f (affW 0) < pStar + (f xHat - pStar + 1)
      rw [haffW_apply 0, ZeroMemClass.coe_zero, zero_add]; linarith
    · change g i (affW 0) < 0
      rw [haffW_apply 0, ZeroMemClass.coe_zero, zero_add]; exact hxHat_neg i
  have hB_conv : Convex ℝ B := by
    rintro ⟨⟨u₁, v₁⟩, w₁⟩ ⟨y₁, hy₁, hf₁, hg₁, hH₁⟩ ⟨⟨u₂, v₂⟩, w₂⟩
      ⟨y₂, hy₂, hf₂, hg₂, hH₂⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hX_W_conv.interior hy₁ hy₂ ha hb hab, ?_, fun i ↦ ?_, ?_⟩
    · have hcf := hf_W_conv.2 (interior_subset hy₁) (interior_subset hy₂) ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hcf
      have hlt := convex_combo_lt_real hf₁ hf₂ ha hb hab
      have hsplit : a * (pStar + u₁) + b * (pStar + u₂) = pStar + (a * u₁ + b * u₂) := by
        linear_combination pStar * hab
      change f_W (a • y₁ + b • y₂) < pStar + (a * u₁ + b * u₂); linarith
    · have hcg := (hg_W_conv i).2 (interior_subset hy₁) (interior_subset hy₂) ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hcg
      have hlt := convex_combo_lt_real (hg₁ i) (hg₂ i) ha hb hab
      change g_W i (a • y₁ + b • y₂) < a * v₁ i + b * v₂ i; linarith
    · change H_R (a • y₁ + b • y₂) = a • w₁ + b • w₂
      rw [map_add, map_smul, map_smul, hH₁, hH₂]
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨⟨u₀, v₀⟩, w₀⟩ ⟨y₀, hy₀, hf₀, hg₀, hH₀⟩
    let ψ : (ℝ × (ι₁ → ℝ)) × R → W := fun p ↦ y₀ + S (p.2 - w₀)
    have hψ_cont : Continuous ψ :=
      continuous_const.add (S.continuous.comp (continuous_snd.sub continuous_const))
    have hψ_at : ψ ((u₀, v₀), w₀) = y₀ := by simp [ψ]
    have hψ_int : ∀ᶠ p in 𝓝 ((u₀, v₀), w₀), ψ p ∈ interior X_W :=
      hψ_cont.continuousAt.preimage_mem_nhds (by rw [hψ_at]; exact isOpen_interior.mem_nhds hy₀)
    have hf_ev : ∀ᶠ p in 𝓝 ((u₀, v₀), w₀), f_W (ψ p) < pStar + p.1.1 := by
      have hf_at : ContinuousAt (f_W ∘ ψ) ((u₀, v₀), w₀) :=
        (hf_W_cont.continuousAt (isOpen_interior.mem_nhds hy₀)).comp_of_eq
          hψ_cont.continuousAt hψ_at
      have hr_at : ContinuousAt (fun p : (ℝ × (ι₁ → ℝ)) × R ↦ pStar + p.1.1) ((u₀, v₀), w₀) :=
        (continuous_const.add (continuous_fst.comp continuous_fst)).continuousAt
      exact hf_at.eventually_lt hr_at (by simpa [hψ_at] using hf₀)
    have hg_ev : ∀ᶠ p in 𝓝 ((u₀, v₀), w₀), ∀ i, g_W i (ψ p) < p.1.2 i := by
      rw [eventually_all]
      intro i
      have hg_at : ContinuousAt (g_W i ∘ ψ) ((u₀, v₀), w₀) :=
        ((hg_W_cont i).continuousAt (isOpen_interior.mem_nhds hy₀)).comp_of_eq
          hψ_cont.continuousAt hψ_at
      have hv_at : ContinuousAt (fun p : (ℝ × (ι₁ → ℝ)) × R ↦ p.1.2 i) ((u₀, v₀), w₀) :=
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).continuousAt
      exact hg_at.eventually_lt hv_at (by simpa [hψ_at] using hg₀ i)
    filter_upwards [hψ_int, hf_ev, hg_ev] with p hp_int hpf hpg
    refine ⟨ψ p, hp_int, hpf, hpg, ?_⟩
    simp [ψ, map_add, hH₀, hHRS]
  have h0_not_mem : (0 : (ℝ × (ι₁ → ℝ)) × R) ∉ B := by
    rintro ⟨y, hy, hfy, hgy, hHy⟩
    have hy_mem : affW y ∈ X := (interior_subset hy : y ∈ X_W)
    have hfeas : affW y ∈ convexProgramFeasible X g h := by
      refine ⟨hy_mem, fun i ↦ (hgy i).le, fun j ↦ ?_⟩
      rw [← hH_apply y j]
      change (H_R y : ι₂ → ℝ) j = 0
      rw [hHy]; rfl
    have hle : pStar ≤ f_W y := csInf_le hbdd (mem_image_of_mem f hfeas)
    dsimp only [Prod.fst_zero, Prod.snd_zero, add_zero] at hfy
    linarith
  obtain ⟨L, hL_sep⟩ := _root_.geometric_hahn_banach_point_open hB_conv hB_open h0_not_mem
  have hL_pos : ∀ p ∈ B, 0 < L p := fun p hp ↦ by simpa only [map_zero] using hL_sep p hp
  let α : ℝ := L ((1, 0), 0)
  let lam₀ : ι₁ → ℝ := fun i ↦ L ((0, Pi.single i 1), 0)
  let mu_R : StrongDual ℝ R :=
    L.comp (ContinuousLinearMap.inr ℝ (ℝ × (ι₁ → ℝ)) R)
  have hL_decomp : ∀ (u : ℝ) (v : ι₁ → ℝ) (w : R),
      L ((u, v), w) = α * u + (∑ i, lam₀ i * v i) + mu_R w := fun u v w ↦ by
    let inl₁ : (ℝ × (ι₁ → ℝ)) →L[ℝ] ((ℝ × (ι₁ → ℝ)) × R) :=
      ContinuousLinearMap.inl ℝ (ℝ × (ι₁ → ℝ)) R
    let inr₂ : (ι₁ → ℝ) →L[ℝ] (ℝ × (ι₁ → ℝ)) :=
      ContinuousLinearMap.inr ℝ ℝ (ι₁ → ℝ)
    let Lv : (ι₁ → ℝ) →L[ℝ] ℝ := L.comp (inl₁.comp inr₂)
    have hsplit : ((u, v), w) = u • (((1 : ℝ), (0 : ι₁ → ℝ)), (0 : R)) +
        inl₁ (inr₂ v) + ((0, 0), w) := by
      ext <;> simp [inl₁, inr₂]
    have hv_sum : Lv v = ∑ i, lam₀ i * v i := by
      have hpi := pi_eq_sum_univ' v
      conv_lhs => rw [hpi, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, map_smul, smul_eq_mul]
    change u * α + Lv v + mu_R w = α * u + (∑ i, lam₀ i * v i) + mu_R w
    rw [hv_sum, mul_comm u α]
  have hα_nonneg : 0 ≤ α := nonneg_of_pos_mul_add_const
    (c := α * (f xHat - pStar + 1)) fun t ht ↦ by
      have hp : ((f xHat - pStar + 1 + t, 0), (0 : R)) ∈ B := by
        refine ⟨0, h0_int, ?_, fun i ↦ ?_, map_zero H_R⟩
        · change f (affW 0) < pStar + (f xHat - pStar + 1 + t)
          rw [haffW_apply 0, ZeroMemClass.coe_zero, zero_add]; linarith
        · change g i (affW 0) < 0
          rw [haffW_apply 0, ZeroMemClass.coe_zero, zero_add]; exact hxHat_neg i
      have hpos := hL_pos _ hp
      rw [hL_decomp] at hpos
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, map_zero, add_zero] at hpos
      linarith
  have hlam₀_nonneg : ∀ i, 0 ≤ lam₀ i := fun i ↦
    nonneg_of_pos_mul_add_const (c := α * (f xHat - pStar + 1)) fun t ht ↦ by
      have hp : ((f xHat - pStar + 1, Pi.single (M := fun _ ↦ ℝ) i t), (0 : R)) ∈ B := by
        refine ⟨0, h0_int, ?_, fun j ↦ ?_, map_zero H_R⟩
        · change f (affW 0) < pStar + (f xHat - pStar + 1)
          rw [haffW_apply 0, ZeroMemClass.coe_zero, zero_add]; linarith
        · change g j (affW 0) < Pi.single (M := fun _ ↦ ℝ) i t j
          rw [haffW_apply 0, ZeroMemClass.coe_zero, zero_add]
          by_cases hj : j = i
          · subst hj; simpa using (hxHat_neg j).trans ht
          · simpa [Pi.single_eq_of_ne hj] using hxHat_neg j
      have hpos := hL_pos _ hp
      rw [hL_decomp] at hpos
      have hsum_single : ∑ j, lam₀ j * Pi.single (M := fun _ ↦ ℝ) i t j = lam₀ i * t := by
        simp [Pi.single_apply]
      rw [hsum_single, map_zero, add_zero] at hpos
      linarith
  have hX_ineq : ∀ x ∈ X, ∀ (w : W), affW w = x →
      0 ≤ α * (f x - pStar) + (∑ i, lam₀ i * g i x) + mu_R (H_R w) := by
    intro x hx w hw_eq
    have hw_mem : w ∈ X_W := by change affW w ∈ X; rwa [hw_eq]
    have hfw : f_W w = f x := by simp [f_W, hw_eq]
    have hgw : ∀ i, g_W i w = g i x := fun i ↦ by simp [g_W, hw_eq]
    have hf0 : f_W 0 = f xHat := by
      change f (affW 0) = f xHat; rw [haffW_apply 0, ZeroMemClass.coe_zero, zero_add]
    have hg0 : ∀ i, g_W i 0 = g i xHat := fun i ↦ by
      change g i (affW 0) = g i xHat; rw [haffW_apply 0, ZeroMemClass.coe_zero, zero_add]
    refine nonneg_of_affine_param_pos (B₀ := α * (f xHat - f x) +
      (∑ i, lam₀ i * (g i xHat - g i x)) - mu_R (H_R w)) (C₀ := α + ∑ i, lam₀ i)
      fun θ hθ ε hε ↦ ?_
    let y : W := (1 - θ) • w
    have h01 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have hsum1 : θ + (1 - θ) = 1 := by ring
    have hy_int : y ∈ interior X_W := by
      have hcomb := hX_W_conv.combo_interior_self_mem_interior h0_int hw_mem hθ.1 h01 hsum1
      simpa [y, smul_zero, zero_add] using hcomb
    have hp_mem : ((f_W y - pStar + ε, fun i ↦ g_W i y + ε), H_R y) ∈ B :=
      ⟨y, hy_int, by linarith, fun i ↦ by linarith, rfl⟩
    have hpos := hL_pos _ hp_mem
    rw [hL_decomp] at hpos
    have hfy_conv : f_W y ≤ θ * f xHat + (1 - θ) * f x := by
      have h := hf_W_conv.2 (interior_subset h0_int) hw_mem hθ.1.le h01 hsum1
      simpa [y, smul_zero, zero_add, smul_eq_mul, hf0, hfw] using h
    have hgy_conv : ∀ i, g_W i y ≤ θ * g i xHat + (1 - θ) * g i x := fun i ↦ by
      have h := (hg_W_conv i).2 (interior_subset h0_int) hw_mem hθ.1.le h01 hsum1
      simpa [y, smul_zero, zero_add, smul_eq_mul, hg0 i, hgw i] using h
    have hHy : mu_R (H_R y) = (1 - θ) * mu_R (H_R w) := by
      simp [y, map_smul, smul_eq_mul]
    have hsum_bound : ∑ i, lam₀ i * (g_W i y + ε) ≤
        ∑ i, lam₀ i * (θ * g i xHat + (1 - θ) * g i x + ε) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith [hgy_conv i])
        (hlam₀_nonneg i)
    have hsum_split : ∑ i, lam₀ i * (θ * g i xHat + (1 - θ) * g i x + ε) =
        (∑ i, lam₀ i * g i x) + θ * (∑ i, lam₀ i * (g i xHat - g i x)) +
          ε * (∑ i, lam₀ i) := by
      have hterm : ∀ i, lam₀ i * (θ * g i xHat + (1 - θ) * g i x + ε) =
          lam₀ i * g i x + θ * (lam₀ i * (g i xHat - g i x)) + ε * lam₀ i := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hf_bound : α * (f_W y - pStar + ε) ≤ α * (θ * f xHat + (1 - θ) * f x - pStar + ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hα_nonneg
    linarith [hpos, hf_bound, hsum_bound, hsum_split, hHy]
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nonneg fun hα_zero ↦ ?_
    have hα0 : α = 0 := hα_zero.symm
    have h0_eq : affW 0 = xHat := by
      rw [haffW_apply 0, ZeroMemClass.coe_zero, zero_add]
    have hSl_ineq := hX_ineq xHat hxHat_X 0 h0_eq
    rw [hα0, zero_mul, zero_add, map_zero, map_zero, add_zero] at hSl_ineq
    have hnp : ∀ i ∈ Finset.univ, lam₀ i * g i xHat ≤ 0 := fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam₀_nonneg i) (hxHat_neg i).le
    have hsum_zero := (Finset.sum_eq_zero_iff_of_nonpos hnp).1
      (le_antisymm (Finset.sum_nonpos hnp) hSl_ineq)
    have hlam₀_zero : ∀ i, lam₀ i = 0 := fun i ↦
      (mul_eq_zero.1 (hsum_zero i (Finset.mem_univ i))).resolve_right (hxHat_neg i).ne
    have hmu_nonneg_W : ∀ w ∈ X_W, 0 ≤ mu_R (H_R w) := fun w hw ↦ by
      have hw_ineq := hX_ineq (affW w) hw w rfl
      simp only [hα0, zero_mul, hlam₀_zero, Finset.sum_const_zero, zero_add] at hw_ineq
      exact hw_ineq
    have hmu_zero : ∀ r : R, mu_R r = 0 := fun r ↦ by
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds h0_int)
      set t : ℝ := δ / (2 * (‖S r‖ + 1))
      have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
      have hnorm_lt : ‖t • S r‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have _hS1 : 0 < ‖S r‖ + 1 := by positivity
        calc t * ‖S r‖ < t * (‖S r‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ht_pos
          _ = δ / 2 := by dsimp only [t]; field_simp
          _ < δ := half_lt_self hδ_pos
      have hp_mem : t • S r ∈ X_W := interior_subset (hδ_ball (by simpa using hnorm_lt))
      have hn_mem : -(t • S r) ∈ X_W := interior_subset (hδ_ball (by simpa using hnorm_lt))
      have hp_ineq := hmu_nonneg_W (t • S r) hp_mem
      have hn_ineq := hmu_nonneg_W (-(t • S r)) hn_mem
      rw [map_smul, map_smul, hHRS, smul_eq_mul] at hp_ineq
      rw [map_neg, map_neg, map_smul, map_smul, hHRS, smul_eq_mul] at hn_ineq
      nlinarith
    have hp₀_pos : 0 < L ((f xHat - pStar + 1, 0), (0 : R)) := hL_pos p₀ hp₀_mem
    rw [hL_decomp, hα0, zero_mul, zero_add] at hp₀_pos
    simp [hlam₀_zero, hmu_zero] at hp₀_pos
  let lam : ι₁ → ℝ := fun i ↦ lam₀ i / α
  let φ_R : R →ₗ[ℝ] ℝ := (1 / α) • mu_R.toLinearMap
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ_R
  let mu : ι₂ → ℝ := fun j ↦ ψ (Pi.single j 1)
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ div_nonneg (hlam₀_nonneg i) hα_pos.le
  have hlower : ∀ x ∈ X, pStar ≤ convexProgramLagrangian f g h x lam mu := by
    intro x hx
    let w : W := ⟨x - xHat,
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ X hx)
        (subset_affineSpan ℝ X hxHat_X)⟩
    have hw_eq : affW w = x := by
      rw [haffW_apply w]; exact sub_add_cancel x xHat
    have hineq := hX_ineq x hx w hw_eq
    have hmu_eq : ∑ j, mu j * h j x = mu_R (H_R w) / α := by
      have hH_sum : ∑ j, mu j * h j x = ∑ j, H w j * ψ (Pi.single j 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hH_apply w j, hw_eq, mul_comm]
      rw [hH_sum]
      have hψ_eq : ∑ j, H w j * ψ (Pi.single j 1) = ψ (H w) := by
        conv_rhs => rw [pi_eq_sum_univ' (H w), map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rw [hψ_eq]
      have hcomp := LinearMap.congr_fun hψ (H_R w)
      change ψ (H w) = (1 / α) * mu_R (H_R w) at hcomp
      rw [hcomp, one_div, inv_mul_eq_div]
    have hdiv : 0 ≤ (α * (f x - pStar) + (∑ i, lam₀ i * g i x) + mu_R (H_R w)) / α :=
      div_nonneg hineq hα_pos.le
    have hsum_div : (∑ i, lam₀ i * g i x) / α = ∑ i, lam i * g i x := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [lam]; ring
    have hsplit : (α * (f x - pStar) + (∑ i, lam₀ i * g i x) + mu_R (H_R w)) / α =
        f x - pStar + (∑ i, lam i * g i x) + ∑ j, mu j * h j x := by
      rw [add_div, add_div, mul_div_cancel_left₀ _ hα_pos.ne', hsum_div, hmu_eq]
    rw [hsplit] at hdiv
    rw [convexProgramLagrangian_apply]
    linarith
  refine ⟨lam, mu, hlam_nonneg, hlower, ?_⟩
  have hbdd_L : BddBelow ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X) :=
    ⟨pStar, fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hlower x hx⟩
  exact le_antisymm
    (convexProgram_weak_duality ⟨xHat, hxHat_feas⟩ hlam_nonneg hbdd_L)
    (le_csInf (hX_ne.image _) fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hlower x hx)

/-- Convenience wrapper for `exists_dual_eq_sInf_of_intrinsicSlater` taking
`HasIntrinsicSlater X g h`. -/
theorem HasIntrinsicSlater.exists_dual_eq_sInf
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i))
    (hs : HasIntrinsicSlater X g h)
    (hbdd : BddBelow (f '' convexProgramFeasible X g h)) :
    ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
      (∀ x ∈ X, sInf (f '' convexProgramFeasible X g h) ≤
        convexProgramLagrangian f g h x lam mu) ∧
      sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X) =
        sInf (f '' convexProgramFeasible X g h) :=
  exists_dual_eq_sInf_of_intrinsicSlater hs.nonempty_domain hf.1 hf hg hs hbdd

/-- **Strong Lagrangian duality (`sSup` over dual lower bounds)** under intrinsic Slater:
`sInf (f '' convexProgramFeasible X g h)` equals the supremum of all `v : ℝ` admitting dual
multipliers `(lam, mu)` with `lam ≥ 0` and `∀ x ∈ X, v ≤ L x lam mu`. -/
theorem sInf_eq_sSup_sInf_lagrangian_of_intrinsicSlater
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i))
    (hSlater : ∃ xHat ∈ intrinsicInterior ℝ X, (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible X g h)) :
    sInf (f '' convexProgramFeasible X g h) =
      sSup {v : ℝ | ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
        ∀ x ∈ X, v ≤ convexProgramLagrangian f g h x lam mu} := by
  obtain ⟨lam, mu, hlam, hlower, -⟩ :=
    exists_dual_eq_sInf_of_intrinsicSlater hX_ne hX_conv hf hg hSlater hbdd
  obtain ⟨xHat, hxHat_int, hxHat_neg, hxHat_eq⟩ := hSlater
  have hxHat_feas : xHat ∈ convexProgramFeasible X g h :=
    ⟨intrinsicInterior_subset hxHat_int, fun i ↦ (hxHat_neg i).le, hxHat_eq⟩
  set S : Set ℝ := {v : ℝ | ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
    ∀ x ∈ X, v ≤ convexProgramLagrangian f g h x lam mu}
  have hp_mem : sInf (f '' convexProgramFeasible X g h) ∈ S := ⟨lam, mu, hlam, hlower⟩
  have hS_bdd : BddAbove S := by
    refine ⟨f xHat, ?_⟩
    rintro v ⟨lam', mu', hlam', hv⟩
    exact le_of_forall_le_convexProgramLagrangian hxHat_feas hlam' hv
  refine le_antisymm (le_csSup hS_bdd hp_mem) (csSup_le ⟨_, hp_mem⟩ ?_)
  rintro v ⟨lam', mu', hlam', hv⟩
  refine le_csInf ⟨f xHat, mem_image_of_mem f hxHat_feas⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_of_forall_le_convexProgramLagrangian hx hlam' hv

/-- **Strong Lagrangian duality (`sSup` over bounded-below Lagrangian infima)** under intrinsic
Slater (Geiger–Kanzow 2002, Theorem 6.13). -/
theorem sInf_eq_sSup_dual_values_of_intrinsicSlater
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i))
    (hSlater : ∃ xHat ∈ intrinsicInterior ℝ X, (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible X g h)) :
    sInf (f '' convexProgramFeasible X g h) =
      sSup {d : ℝ | ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
        BddBelow ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X) ∧
        d = sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X)} := by
  obtain ⟨lam, mu, hlam, hlower, heq⟩ :=
    exists_dual_eq_sInf_of_intrinsicSlater hX_ne hX_conv hf hg hSlater hbdd
  obtain ⟨xHat, hxHat_int, hxHat_neg, hxHat_eq⟩ := hSlater
  have hxHat_feas : xHat ∈ convexProgramFeasible X g h :=
    ⟨intrinsicInterior_subset hxHat_int, fun i ↦ (hxHat_neg i).le, hxHat_eq⟩
  set T : Set ℝ := {d : ℝ | ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
    BddBelow ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X) ∧
    d = sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X)}
  have hbdd_L : BddBelow ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X) :=
    ⟨sInf (f '' convexProgramFeasible X g h), fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hlower x hx⟩
  have hp_mem : sInf (f '' convexProgramFeasible X g h) ∈ T :=
    ⟨lam, mu, hlam, hbdd_L, heq.symm⟩
  have hT_le : ∀ d ∈ T, d ≤ sInf (f '' convexProgramFeasible X g h) := by
    rintro d ⟨lam', mu', hlam', hbdd', rfl⟩
    exact convexProgram_weak_duality ⟨xHat, hxHat_feas⟩ hlam' hbdd'
  exact le_antisymm
    (le_csSup ⟨sInf (f '' convexProgramFeasible X g h), hT_le⟩ hp_mem)
    (csSup_le ⟨_, hp_mem⟩ hT_le)

/-- **Extended-real strong Lagrangian duality under intrinsic Slater**:
`((sInf (f '' convexProgramFeasible X g h) : ℝ) : EReal) = ⨆ (lam : {l // l ≥ 0}) (mu), ⨅ x : X, L`.
-/
theorem sInf_eq_iSup_iInf_ereal_of_intrinsicSlater
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i))
    (hSlater : ∃ xHat ∈ intrinsicInterior ℝ X, (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible X g h)) :
    ((sInf (f '' convexProgramFeasible X g h) : ℝ) : EReal) =
      ⨆ (lam : {l : ι₁ → ℝ // ∀ i, 0 ≤ l i}) (mu : ι₂ → ℝ),
        ⨅ x : X, (convexProgramLagrangian f g h x.1 lam.1 mu : EReal) := by
  obtain ⟨lam, mu, hlam, hlower, -⟩ :=
    exists_dual_eq_sInf_of_intrinsicSlater hX_ne hX_conv hf hg hSlater hbdd
  obtain ⟨xHat, hxHat_int, hxHat_neg, hxHat_eq⟩ := hSlater
  have hxHat_X : xHat ∈ X := intrinsicInterior_subset hxHat_int
  have hxHat_feas : xHat ∈ convexProgramFeasible X g h :=
    ⟨hxHat_X, fun i ↦ (hxHat_neg i).le, hxHat_eq⟩
  refine le_antisymm ?_ ?_
  · refine le_iSup_of_le ⟨lam, hlam⟩ (le_iSup_of_le mu (le_iInf fun x ↦ ?_))
    exact EReal.coe_le_coe (hlower x.1 x.2)
  · refine iSup₂_le fun lam' mu' ↦ ?_
    have hweak := convexProgram_weak_duality_ereal (X := X) (f := f) (g := g) (h := h)
      lam'.1 mu' lam'.2
    cases hq : (⨅ x : X, (convexProgramLagrangian f g h x.1 lam'.1 mu' : EReal)) with
    | bot => exact bot_le
    | top =>
      have hle := hweak.trans
        (iInf_le (fun x : convexProgramFeasible X g h ↦ (f x.1 : EReal)) ⟨xHat, hxHat_feas⟩)
      rw [hq] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top (f xHat)))
    | coe r =>
      refine EReal.coe_le_coe (le_csInf ⟨f xHat, mem_image_of_mem f hxHat_feas⟩ ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hle := hweak.trans
        (iInf_le (fun y : convexProgramFeasible X g h ↦ (f y.1 : EReal)) ⟨x, hx⟩)
      rw [hq] at hle
      exact EReal.coe_le_coe_iff.1 hle

/-- **Complementary slackness and saddle-point characterization** at any primal minimizer
under intrinsic Slater. -/
theorem exists_saddle_of_isMin_of_intrinsicSlater
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i))
    (hs : HasIntrinsicSlater X g h)
    (hbdd : BddBelow (f '' convexProgramFeasible X g h))
    {xStar : E} (hxStar : xStar ∈ convexProgramFeasible X g h)
    (hmin : IsMinOn f (convexProgramFeasible X g h) xStar) :
    ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
      (∀ i, lam i * g i xStar = 0) ∧
      (∀ (lam' : ι₁ → ℝ) (mu' : ι₂ → ℝ), (∀ i, 0 ≤ lam' i) →
        convexProgramLagrangian f g h xStar lam' mu' ≤
          convexProgramLagrangian f g h xStar lam mu) ∧
      (∀ x ∈ X, convexProgramLagrangian f g h xStar lam mu ≤
        convexProgramLagrangian f g h x lam mu) := by
  obtain ⟨lam, mu, hlam, hlower, -⟩ := hs.exists_dual_eq_sInf hf hg hbdd
  have hpStar : sInf (f '' convexProgramFeasible X g h) = f xStar :=
    le_antisymm (csInf_le hbdd (mem_image_of_mem f hxStar))
      (le_csInf ⟨f xStar, mem_image_of_mem f hxStar⟩ fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hmin hy)
  have hle_L := hlower xStar hxStar.1
  rw [hpStar] at hle_L
  have hL_le := convexProgramLagrangian_le_of_feasible (X := X) (f := f) (g := g) (h := h)
    mu hxStar hlam
  have hL_eq : convexProgramLagrangian f g h xStar lam mu = f xStar := le_antisymm hL_le hle_L
  have hsum_h : ∑ j, mu j * h j xStar = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hxStar.2.2 j, mul_zero]
  have hsum_g : ∑ i, lam i * g i xStar = 0 := by
    have hL' := hL_eq
    rw [convexProgramLagrangian_apply, hsum_h, add_zero] at hL'
    linarith
  have hcompl : ∀ i, lam i * g i xStar = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam k) (hxStar.2.1 k)).1 hsum_g i (Finset.mem_univ i)
  refine ⟨lam, mu, hlam, hcompl, fun lam' mu' hlam' ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hL_eq]
    exact convexProgramLagrangian_le_of_feasible mu' hxStar hlam'
  · rw [hL_eq, ← hpStar]
    exact hlower x hx

end StrongDuality

/-! ### 3. Product Sets and Probability Simplex Specializations (`V → ℝ`) -/

section ProductIntrinsic

variable {κ : Type u'} [Finite κ] {F : κ → Type u}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]

/-- The coordinatewise product of intrinsic interiors is contained in the intrinsic interior of the
product set `Set.univ.pi S`. -/
theorem pi_intrinsicInterior_subset (S : ∀ k : κ, Set (F k)) :
    Set.univ.pi (fun k ↦ intrinsicInterior ℝ (S k)) ⊆ intrinsicInterior ℝ (Set.univ.pi S) := by
  classical
  have := Fintype.ofFinite κ
  intro x hx
  have hU_open : ∀ k : κ, ∃ V_k : Set (F k), IsOpen V_k ∧ x k ∈ V_k ∧
      V_k ∩ (affineSpan ℝ (S k) : Set (F k)) ⊆ S k := fun k ↦ by
    obtain ⟨yA, hyA_int, hyA_eq⟩ := mem_intrinsicInterior.1 (hx k (mem_univ k))
    obtain ⟨V_k, hV_open, hV_pre⟩ := isOpen_induced_iff.1
      (isOpen_interior (s := ((Subtype.val : affineSpan ℝ (S k) → F k) ⁻¹' S k)))
    refine ⟨V_k, hV_open, ?_, ?_⟩
    · have hyA_in : yA ∈ (Subtype.val : affineSpan ℝ (S k) → F k) ⁻¹' V_k := by
        rw [hV_pre]; exact hyA_int
      simpa [hyA_eq] using hyA_in
    · intro z ⟨hzV, hz_aff⟩
      have hz_pre : (⟨z, hz_aff⟩ : affineSpan ℝ (S k)) ∈
          (Subtype.val : affineSpan ℝ (S k) → F k) ⁻¹' V_k := hzV
      rw [hV_pre] at hz_pre
      exact (interior_subset hz_pre :
        (⟨z, hz_aff⟩ : affineSpan ℝ (S k)) ∈ (Subtype.val : affineSpan ℝ (S k) → F k) ⁻¹' S k)
  choose V hV_open hxV hV_sub using hU_open
  let A_pi : AffineSubspace ℝ (∀ k : κ, F k) :=
    { carrier := Set.univ.pi (fun k ↦ (affineSpan ℝ (S k) : Set (F k)))
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ k _ ↦
        (affineSpan ℝ (S k)).smul_vsub_vadd_mem c (hp₁ k (mem_univ k))
          (hp₂ k (mem_univ k)) (hp₃ k (mem_univ k)) }
  have hspan_le : affineSpan ℝ (Set.univ.pi S) ≤ A_pi :=
    affineSpan_le.2 fun y hy k _ ↦ subset_affineSpan ℝ (S k) (hy k (mem_univ k))
  let P_open : Set (∀ k : κ, F k) := Set.univ.pi V
  have hP_open : IsOpen P_open := isOpen_set_pi Set.finite_univ fun k _ ↦ hV_open k
  let Q : Set (affineSpan ℝ (Set.univ.pi S)) :=
    (Subtype.val : affineSpan ℝ (Set.univ.pi S) → ∀ k : κ, F k) ⁻¹' P_open
  have hQ_open : IsOpen Q := hP_open.preimage continuous_subtype_val
  have hQ_sub : Q ⊆ (Subtype.val : affineSpan ℝ (Set.univ.pi S) → ∀ k : κ, F k) ⁻¹'
      Set.univ.pi S := by
    intro y hy k _
    exact hV_sub k ⟨hy k (mem_univ k), hspan_le y.2 k (mem_univ k)⟩
  have hx_mem : x ∈ Set.univ.pi S := fun k _ ↦ intrinsicInterior_subset (hx k (mem_univ k))
  rw [mem_intrinsicInterior]
  refine ⟨⟨x, subset_affineSpan ℝ (Set.univ.pi S) hx_mem⟩, ?_, rfl⟩
  exact (interior_maximal hQ_sub hQ_open) fun k _ ↦ hxV k

end ProductIntrinsic

section ProductDuality

variable {κ : Type u'} [Finite κ] {F : κ → Type u}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  [∀ k, FiniteDimensional ℝ (F k)]
  {ι₁ : Type v} {ι₂ : Type w} [Fintype ι₁] [Fintype ι₂]
  {S : ∀ k : κ, Set (F k)} {f : (∀ k : κ, F k) → ℝ}
  {g : ι₁ → (∀ k : κ, F k) → ℝ} {h : ι₂ → (∀ k : κ, F k) →ᵃ[ℝ] ℝ}

/-- **Strong duality and dual attainment on finite products of convex sets** when a feasible
point has every coordinate in `intrinsicInterior ℝ (S k)`. -/
theorem exists_dual_eq_sInf_of_intrinsicSlater_pi
    (hS_conv : ∀ k, Convex ℝ (S k))
    (hf : ConvexOn ℝ (Set.univ.pi S) f) (hg : ∀ i, ConvexOn ℝ (Set.univ.pi S) (g i))
    (hSlater : ∃ xHat : ∀ k : κ, F k,
      (∀ k, xHat k ∈ intrinsicInterior ℝ (S k)) ∧ (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible (Set.univ.pi S) g h)) :
    ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
      (∀ x ∈ Set.univ.pi S, sInf (f '' convexProgramFeasible (Set.univ.pi S) g h) ≤
        convexProgramLagrangian f g h x lam mu) ∧
      sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' Set.univ.pi S) =
        sInf (f '' convexProgramFeasible (Set.univ.pi S) g h) := by
  have := Fintype.ofFinite κ
  obtain ⟨xHat, hxHat_int, hxHat_neg, hxHat_eq⟩ := hSlater
  have hxHat_pi_int : xHat ∈ intrinsicInterior ℝ (Set.univ.pi S) :=
    pi_intrinsicInterior_subset S fun k _ ↦ hxHat_int k
  have hpi_ne : (Set.univ.pi S).Nonempty := ⟨xHat, intrinsicInterior_subset hxHat_pi_int⟩
  have hpi_conv : Convex ℝ (Set.univ.pi S) := convex_pi fun k _ ↦ hS_conv k
  exact exists_dual_eq_sInf_of_intrinsicSlater hpi_ne hpi_conv hf hg
    ⟨xHat, hxHat_pi_int, hxHat_neg, hxHat_eq⟩ hbdd

/-- Real `sSup` strong duality on finite products of convex sets under coordinatewise intrinsic
Slater. -/
theorem sInf_eq_sSup_sInf_lagrangian_of_intrinsicSlater_pi
    (hS_conv : ∀ k, Convex ℝ (S k))
    (hf : ConvexOn ℝ (Set.univ.pi S) f) (hg : ∀ i, ConvexOn ℝ (Set.univ.pi S) (g i))
    (hSlater : ∃ xHat : ∀ k : κ, F k,
      (∀ k, xHat k ∈ intrinsicInterior ℝ (S k)) ∧ (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible (Set.univ.pi S) g h)) :
    sInf (f '' convexProgramFeasible (Set.univ.pi S) g h) =
      sSup {v : ℝ | ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
        ∀ x ∈ Set.univ.pi S, v ≤ convexProgramLagrangian f g h x lam mu} := by
  have := Fintype.ofFinite κ
  obtain ⟨xHat, hxHat_int, hxHat_neg, hxHat_eq⟩ := hSlater
  have hxHat_pi_int : xHat ∈ intrinsicInterior ℝ (Set.univ.pi S) :=
    pi_intrinsicInterior_subset S fun k _ ↦ hxHat_int k
  exact sInf_eq_sSup_sInf_lagrangian_of_intrinsicSlater
    ⟨xHat, intrinsicInterior_subset hxHat_pi_int⟩ (convex_pi fun k _ ↦ hS_conv k)
    hf hg ⟨xHat, hxHat_pi_int, hxHat_neg, hxHat_eq⟩ hbdd

/-- Extended-real strong duality on finite products of convex sets under coordinatewise intrinsic
Slater. -/
theorem sInf_eq_iSup_iInf_ereal_of_intrinsicSlater_pi
    (hS_conv : ∀ k, Convex ℝ (S k))
    (hf : ConvexOn ℝ (Set.univ.pi S) f) (hg : ∀ i, ConvexOn ℝ (Set.univ.pi S) (g i))
    (hSlater : ∃ xHat : ∀ k : κ, F k,
      (∀ k, xHat k ∈ intrinsicInterior ℝ (S k)) ∧ (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible (Set.univ.pi S) g h)) :
    ((sInf (f '' convexProgramFeasible (Set.univ.pi S) g h) : ℝ) : EReal) =
      ⨆ (lam : {l : ι₁ → ℝ // ∀ i, 0 ≤ l i}) (mu : ι₂ → ℝ),
        ⨅ x : Set.univ.pi S, (convexProgramLagrangian f g h x.1 lam.1 mu : EReal) := by
  have := Fintype.ofFinite κ
  obtain ⟨xHat, hxHat_int, hxHat_neg, hxHat_eq⟩ := hSlater
  have hxHat_pi_int : xHat ∈ intrinsicInterior ℝ (Set.univ.pi S) :=
    pi_intrinsicInterior_subset S fun k _ ↦ hxHat_int k
  exact sInf_eq_iSup_iInf_ereal_of_intrinsicSlater
    ⟨xHat, intrinsicInterior_subset hxHat_pi_int⟩ (convex_pi fun k _ ↦ hS_conv k)
    hf hg ⟨xHat, hxHat_pi_int, hxHat_neg, hxHat_eq⟩ hbdd

end ProductDuality

section SimplexSpecializations

section SimplexProps

variable {V : Type u} [Fintype V]

/-- Every strictly positive probability vector `p` (`∀ v, 0 < p v` and `∑ v, p v = 1`) lies in
`intrinsicInterior ℝ (unitSimplex V)`. -/
theorem mem_intrinsicInterior_unitSimplex_of_pos {p : V → ℝ}
    (hp_pos : ∀ v, 0 < p v) (hp_sum : ∑ v, p v = 1) :
    p ∈ intrinsicInterior ℝ (unitSimplex V) := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hp_sum
  let m : ℝ := Finset.univ.inf' hne p
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).2 fun v _ ↦ hp_pos v
  have hm_le : ∀ v : V, m ≤ p v := fun v ↦ Finset.inf'_le p (Finset.mem_univ v)
  let A_sum : AffineSubspace ℝ (V → ℝ) :=
    { carrier := {q | ∑ v, q v = 1}
      smul_vsub_vadd_mem' := fun c q₁ q₂ q₃ hq₁ hq₂ hq₃ ↦ by
        change ∑ v, (c * (q₁ v - q₂ v) + q₃ v) = 1
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [show ∑ v, q₁ v = 1 from hq₁, show ∑ v, q₂ v = 1 from hq₂,
          show ∑ v, q₃ v = 1 from hq₃]
        ring }
  have hspan_le : affineSpan ℝ (unitSimplex V) ≤ A_sum :=
    affineSpan_le.2 fun q hq ↦ (mem_unitSimplex_iff.mp hq).2
  let Q : Set (affineSpan ℝ (unitSimplex V)) :=
    (Subtype.val : affineSpan ℝ (unitSimplex V) → V → ℝ) ⁻¹' Metric.ball p m
  have hQ_open : IsOpen Q := Metric.isOpen_ball.preimage continuous_subtype_val
  have hQ_sub : Q ⊆ (Subtype.val : affineSpan ℝ (unitSimplex V) → V → ℝ) ⁻¹' unitSimplex V := by
    intro y hy
    have hysum : ∑ v, (y : V → ℝ) v = 1 := hspan_le y.2
    rw [Set.mem_preimage, mem_unitSimplex_iff]
    refine ⟨fun v ↦ ?_, hysum⟩
    have hdist : ‖(y : V → ℝ) - p‖ < m := by simpa [Q, dist_eq_norm] using hy
    have hcoord : |(y : V → ℝ) v - p v| ≤ ‖(y : V → ℝ) - p‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm ((y : V → ℝ) - p) v
    have hlt : |(y : V → ℝ) v - p v| < p v := (hcoord.trans_lt hdist).trans_le (hm_le v)
    linarith [(abs_lt.1 hlt).1]
  have hp_mem : p ∈ unitSimplex V := mem_unitSimplex_iff.mpr ⟨fun v ↦ (hp_pos v).le, hp_sum⟩
  rw [mem_intrinsicInterior]
  refine ⟨⟨p, subset_affineSpan ℝ (unitSimplex V) hp_mem⟩, ?_, rfl⟩
  exact (interior_maximal hQ_sub hQ_open) (Metric.mem_ball_self hm_pos)

variable (V) in
/-- Exact characterization of the intrinsic interior of `unitSimplex V`:
`intrinsicInterior ℝ (unitSimplex V) = {p : V → ℝ | (∀ v, 0 < p v) ∧ ∑ v, p v = 1}`. -/
theorem intrinsicInterior_unitSimplex_eq :
    intrinsicInterior ℝ (unitSimplex V) = {p : V → ℝ | (∀ v, 0 < p v) ∧ ∑ v, p v = 1} := by
  refine subset_antisymm ?_ fun p ⟨hp_pos, hp_sum⟩ ↦
    mem_intrinsicInterior_unitSimplex_of_pos hp_pos hp_sum
  intro p hp
  have hp_mem : p ∈ unitSimplex V := intrinsicInterior_subset hp
  refine ⟨fun v₀ ↦ ?_, (mem_unitSimplex_iff.mp hp_mem).2⟩
  by_contra! hv₀
  have hpv₀ : p v₀ = 0 := le_antisymm hv₀ ((mem_unitSimplex_iff.mp hp_mem).1 v₀)
  have : Nonempty V := ⟨v₀⟩
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  let p₀ : V → ℝ := fun _ ↦ 1 / (Fintype.card V : ℝ)
  have hp₀_mem : p₀ ∈ unitSimplex V := by
    rw [mem_unitSimplex_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [p₀, hcard_pos.ne']
  rw [mem_intrinsicInterior] at hp
  obtain ⟨pA, hpA_int, hpA_eq⟩ := hp
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.1
    (isOpen_interior (s := ((Subtype.val : affineSpan ℝ (unitSimplex V) → V → ℝ) ⁻¹'
      unitSimplex V)))
  have hpU : p ∈ U := by
    have : pA ∈ (Subtype.val : affineSpan ℝ (unitSimplex V) → V → ℝ) ⁻¹' U := by
      rw [hU_pre]; exact hpA_int
    simpa [hpA_eq] using this
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1 hU_open p hpU
  set t : ℝ := δ / (2 * (‖p - p₀‖ + 1))
  have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
  let q : V → ℝ := AffineMap.lineMap p₀ p (1 + t)
  have hq_eq : q = (1 + t) • (p -ᵥ p₀) +ᵥ p₀ := by
    ext v; simp [q, AffineMap.lineMap_apply_module]; ring
  have hq_aff : q ∈ affineSpan ℝ (unitSimplex V) := by
    rw [hq_eq]
    exact (affineSpan ℝ (unitSimplex V)).smul_vsub_vadd_mem (1 + t)
      (subset_affineSpan ℝ _ hp_mem) (subset_affineSpan ℝ _ hp₀_mem)
      (subset_affineSpan ℝ _ hp₀_mem)
  have hq_dist : dist q p < δ := by
    have hq_sub : q - p = t • (p - p₀) := by
      ext v
      simp only [q, AffineMap.lineMap_apply_module, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [dist_eq_norm, hq_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have _h1 : 0 < ‖p - p₀‖ + 1 := by positivity
    calc t * ‖p - p₀‖ < t * (‖p - p₀‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ht_pos
      _ = δ / 2 := by dsimp only [t]; field_simp
      _ < δ := half_lt_self hδ_pos
  have hq_in_U : (⟨q, hq_aff⟩ : affineSpan ℝ (unitSimplex V)) ∈
      (Subtype.val : affineSpan ℝ (unitSimplex V) → V → ℝ) ⁻¹' U := hδ_ball hq_dist
  rw [hU_pre] at hq_in_U
  have hq_mem : q ∈ unitSimplex V := Set.mem_preimage.mp (interior_subset hq_in_U)
  have hq_nonneg : 0 ≤ q v₀ := (mem_unitSimplex_iff.mp hq_mem).1 v₀
  have hq_val : q v₀ = -t / Fintype.card V := by
    simp only [q, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hpv₀, p₀]
    ring
  rw [hq_val] at hq_nonneg
  have hneg : -t / Fintype.card V < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 ht_pos) hcard_pos
  linarith

section UnitSimplexDuality

variable {ι₁ : Type v} {ι₂ : Type w} [Fintype ι₁] [Fintype ι₂]
  {f : (V → ℝ) → ℝ} {g : ι₁ → (V → ℝ) → ℝ} {h : ι₂ → (V → ℝ) →ᵃ[ℝ] ℝ}

/-- **Strong duality and dual attainment on `unitSimplex V`** when a strictly positive
probability distribution `xHat` satisfies `g i xHat < 0` and `h j xHat = 0`. -/
theorem exists_dual_eq_sInf_unitSimplex
    (hf : ConvexOn ℝ (unitSimplex V) f) (hg : ∀ i, ConvexOn ℝ (unitSimplex V) (g i))
    (hSlater : ∃ xHat : V → ℝ, (∀ v, 0 < xHat v) ∧ ∑ v, xHat v = 1 ∧
      (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible (unitSimplex V) g h)) :
    ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
      (∀ x ∈ unitSimplex V, sInf (f '' convexProgramFeasible (unitSimplex V) g h) ≤
        convexProgramLagrangian f g h x lam mu) ∧
      sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' unitSimplex V) =
        sInf (f '' convexProgramFeasible (unitSimplex V) g h) := by
  obtain ⟨xHat, hx_pos, hx_sum, hx_neg, hx_eq⟩ := hSlater
  have hx_int : xHat ∈ intrinsicInterior ℝ (unitSimplex V) :=
    mem_intrinsicInterior_unitSimplex_of_pos hx_pos hx_sum
  exact exists_dual_eq_sInf_of_intrinsicSlater
    ⟨xHat, intrinsicInterior_subset hx_int⟩ (convex_unitSimplex V) hf hg
    ⟨xHat, hx_int, hx_neg, hx_eq⟩ hbdd

/-- Real `sSup` strong duality on `unitSimplex V` under strictly positive Slater feasibility. -/
theorem sInf_eq_sSup_sInf_lagrangian_unitSimplex
    (hf : ConvexOn ℝ (unitSimplex V) f) (hg : ∀ i, ConvexOn ℝ (unitSimplex V) (g i))
    (hSlater : ∃ xHat : V → ℝ, (∀ v, 0 < xHat v) ∧ ∑ v, xHat v = 1 ∧
      (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible (unitSimplex V) g h)) :
    sInf (f '' convexProgramFeasible (unitSimplex V) g h) =
      sSup {v : ℝ | ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
        ∀ x ∈ unitSimplex V, v ≤ convexProgramLagrangian f g h x lam mu} := by
  obtain ⟨xHat, hx_pos, hx_sum, hx_neg, hx_eq⟩ := hSlater
  have hx_int : xHat ∈ intrinsicInterior ℝ (unitSimplex V) :=
    mem_intrinsicInterior_unitSimplex_of_pos hx_pos hx_sum
  exact sInf_eq_sSup_sInf_lagrangian_of_intrinsicSlater
    ⟨xHat, intrinsicInterior_subset hx_int⟩ (convex_unitSimplex V) hf hg
    ⟨xHat, hx_int, hx_neg, hx_eq⟩ hbdd

/-- Extended-real strong duality on `unitSimplex V` under strictly positive Slater
feasibility. -/
theorem sInf_eq_iSup_iInf_ereal_unitSimplex
    (hf : ConvexOn ℝ (unitSimplex V) f) (hg : ∀ i, ConvexOn ℝ (unitSimplex V) (g i))
    (hSlater : ∃ xHat : V → ℝ, (∀ v, 0 < xHat v) ∧ ∑ v, xHat v = 1 ∧
      (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible (unitSimplex V) g h)) :
    ((sInf (f '' convexProgramFeasible (unitSimplex V) g h) : ℝ) : EReal) =
      ⨆ (lam : {l : ι₁ → ℝ // ∀ i, 0 ≤ l i}) (mu : ι₂ → ℝ),
        ⨅ x : unitSimplex V, (convexProgramLagrangian f g h x.1 lam.1 mu : EReal) := by
  obtain ⟨xHat, hx_pos, hx_sum, hx_neg, hx_eq⟩ := hSlater
  have hx_int : xHat ∈ intrinsicInterior ℝ (unitSimplex V) :=
    mem_intrinsicInterior_unitSimplex_of_pos hx_pos hx_sum
  exact sInf_eq_iSup_iInf_ereal_of_intrinsicSlater
    ⟨xHat, intrinsicInterior_subset hx_int⟩ (convex_unitSimplex V) hf hg
    ⟨xHat, hx_int, hx_neg, hx_eq⟩ hbdd

end UnitSimplexDuality

end SimplexProps

section PiUnitSimplex

variable {κ : Type u'} (Ω : κ → Type u) [∀ k, Fintype (Ω k)]

/-- Product of probability simplices `{p : ∀ k, Ω k → ℝ | ∀ k, p k ∈ unitSimplex (Ω k)}`. -/
@[expose] def piUnitSimplex : Set (∀ k : κ, Ω k → ℝ) :=
  Set.univ.pi fun k ↦ unitSimplex (Ω k)

/-- Definitional unfolding of `Optimization.piUnitSimplex`. -/
theorem piUnitSimplex_def :
    piUnitSimplex Ω = Set.univ.pi fun k ↦ unitSimplex (Ω k) := rfl

/-- Membership characterization of `Optimization.piUnitSimplex`. -/
@[simp, grind =]
theorem mem_piUnitSimplex_iff {p : ∀ k : κ, Ω k → ℝ} :
    p ∈ piUnitSimplex Ω ↔ ∀ k, (∀ x, 0 ≤ p k x) ∧ ∑ x, p k x = 1 := by
  simp [piUnitSimplex, Set.mem_pi, mem_unitSimplex_iff]

/-- Convexity of the product simplex `piUnitSimplex Ω`. -/
theorem convex_piUnitSimplex : Convex ℝ (piUnitSimplex Ω) :=
  convex_pi fun k _ ↦ convex_unitSimplex (Ω k)

/-- Any coordinatewise strictly positive probability family lies in the intrinsic interior of
`piUnitSimplex Ω`. -/
theorem strictPos_mem_intrinsicInterior_piUnitSimplex [Finite κ]
    {p : ∀ k : κ, Ω k → ℝ} (hp_pos : ∀ k x, 0 < p k x) (hp_sum : ∀ k, ∑ x, p k x = 1) :
    p ∈ intrinsicInterior ℝ (piUnitSimplex Ω) :=
  pi_intrinsicInterior_subset (fun k ↦ unitSimplex (Ω k)) fun k _ ↦
    mem_intrinsicInterior_unitSimplex_of_pos (hp_pos k) (hp_sum k)

variable {Ω} {ι₁ : Type v} {ι₂ : Type w} [Finite κ] [Fintype ι₁] [Fintype ι₂]
  {f : (∀ k : κ, Ω k → ℝ) → ℝ} {g : ι₁ → (∀ k : κ, Ω k → ℝ) → ℝ}
  {h : ι₂ → (∀ k : κ, Ω k → ℝ) →ᵃ[ℝ] ℝ}

/-- **Strong duality and dual attainment on `piUnitSimplex Ω`** under a strictly positive
feasible point. -/
theorem exists_dual_eq_sInf_piUnitSimplex
    (hf : ConvexOn ℝ (piUnitSimplex Ω) f) (hg : ∀ i, ConvexOn ℝ (piUnitSimplex Ω) (g i))
    (hSlater : ∃ xHat : ∀ k : κ, Ω k → ℝ, (∀ k x, 0 < xHat k x) ∧ (∀ k, ∑ x, xHat k x = 1) ∧
      (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible (piUnitSimplex Ω) g h)) :
    ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
      (∀ x ∈ piUnitSimplex Ω, sInf (f '' convexProgramFeasible (piUnitSimplex Ω) g h) ≤
        convexProgramLagrangian f g h x lam mu) ∧
      sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' piUnitSimplex Ω) =
        sInf (f '' convexProgramFeasible (piUnitSimplex Ω) g h) := by
  obtain ⟨xHat, hx_pos, hx_sum, hx_neg, hx_eq⟩ := hSlater
  exact exists_dual_eq_sInf_of_intrinsicSlater_pi (fun k ↦ convex_unitSimplex (Ω k)) hf hg
    ⟨xHat, fun k ↦ mem_intrinsicInterior_unitSimplex_of_pos (hx_pos k) (hx_sum k),
      hx_neg, hx_eq⟩ hbdd

/-- Real `sSup` strong duality on `piUnitSimplex Ω` under a strictly positive feasible point. -/
theorem sInf_eq_sSup_sInf_lagrangian_piUnitSimplex
    (hf : ConvexOn ℝ (piUnitSimplex Ω) f) (hg : ∀ i, ConvexOn ℝ (piUnitSimplex Ω) (g i))
    (hSlater : ∃ xHat : ∀ k : κ, Ω k → ℝ, (∀ k x, 0 < xHat k x) ∧ (∀ k, ∑ x, xHat k x = 1) ∧
      (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible (piUnitSimplex Ω) g h)) :
    sInf (f '' convexProgramFeasible (piUnitSimplex Ω) g h) =
      sSup {v : ℝ | ∃ (lam : ι₁ → ℝ) (mu : ι₂ → ℝ), (∀ i, 0 ≤ lam i) ∧
        ∀ x ∈ piUnitSimplex Ω, v ≤ convexProgramLagrangian f g h x lam mu} := by
  obtain ⟨xHat, hx_pos, hx_sum, hx_neg, hx_eq⟩ := hSlater
  exact sInf_eq_sSup_sInf_lagrangian_of_intrinsicSlater_pi (fun k ↦ convex_unitSimplex (Ω k)) hf hg
    ⟨xHat, fun k ↦ mem_intrinsicInterior_unitSimplex_of_pos (hx_pos k) (hx_sum k),
      hx_neg, hx_eq⟩ hbdd

/-- Extended-real strong duality on `piUnitSimplex Ω` under a strictly positive feasible point. -/
theorem sInf_eq_iSup_iInf_ereal_piUnitSimplex
    (hf : ConvexOn ℝ (piUnitSimplex Ω) f) (hg : ∀ i, ConvexOn ℝ (piUnitSimplex Ω) (g i))
    (hSlater : ∃ xHat : ∀ k : κ, Ω k → ℝ, (∀ k x, 0 < xHat k x) ∧ (∀ k, ∑ x, xHat k x = 1) ∧
      (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0))
    (hbdd : BddBelow (f '' convexProgramFeasible (piUnitSimplex Ω) g h)) :
    ((sInf (f '' convexProgramFeasible (piUnitSimplex Ω) g h) : ℝ) : EReal) =
      ⨆ (lam : {l : ι₁ → ℝ // ∀ i, 0 ≤ l i}) (mu : ι₂ → ℝ),
        ⨅ x : piUnitSimplex Ω, (convexProgramLagrangian f g h x.1 lam.1 mu : EReal) := by
  obtain ⟨xHat, hx_pos, hx_sum, hx_neg, hx_eq⟩ := hSlater
  exact sInf_eq_iSup_iInf_ereal_of_intrinsicSlater_pi (fun k ↦ convex_unitSimplex (Ω k)) hf hg
    ⟨xHat, fun k ↦ mem_intrinsicInterior_unitSimplex_of_pos (hx_pos k) (hx_sum k),
      hx_neg, hx_eq⟩ hbdd

end PiUnitSimplex

end SimplexSpecializations

/-! ### 4. Concrete Nontrivial and Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma convex_combo_sq_diff {a b u v : ℝ} (hab : a + b = 1) :
    a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma convexOn_affine_sub_sq {S : Set (Fin 2 → ℝ)} (hS : Convex ℝ S)
    (k : Fin 2) (c : ℝ) : ConvexOn ℝ S fun x ↦ (x k - c) ^ 2 := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hshift : a * x k + b * y k - c = a * (x k - c) + b * (y k - c) := by
    linear_combination c * hab
  rw [hshift]
  have hid := convex_combo_sq_diff (u := x k - c) (v := y k - c) hab
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x k - c - (y k - c)))]

private lemma interior_empty_of_shift0 {S : Set (Fin 2 → ℝ)}
    (hfail : ∀ (x : Fin 2 → ℝ) (δ : ℝ), 0 < δ → x ∈ S →
      (fun i : Fin 2 ↦ if i = 0 then x 0 + δ else x 1) ∉ S) :
    interior S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 + ε / 2 else x 1
  have hy_dist : dist y x < ε := by
    rw [dist_eq_norm]
    have hy_le : ‖y - x‖ ≤ ε / 2 :=
      (pi_norm_le_iff_of_nonneg (half_pos hε_pos).le).2 fun i ↦ by
        fin_cases i
        · simp [y, Real.norm_eq_abs, abs_of_pos hε_pos]
        · simp [y, (half_pos hε_pos).le]
    exact hy_le.trans_lt (half_lt_self hε_pos)
  exact hfail x (ε / 2) (half_pos hε_pos) (interior_subset hx)
    (interior_subset (hε_ball hy_dist))

/-- **Nontrivial simplex witness on `Fin 2 → ℝ` (`interior X = ∅`)**: minimizing the nonlinear
quadratic `f x = (x 0 - 1) ^ 2 + (x 1) ^ 2` over `X = unitSimplex (Fin 2)` subject to
`g 0 x = (x 0) ^ 2 - 1 / 16 ≤ 0` has empty topological interior `interior X = ∅`, admits the
intrinsic Slater point `![1 / 8, 7 / 8] ∈ intrinsicInterior ℝ X`, has primal optimal value `9 / 8`,
and attains strong duality at `lam = fun _ ↦ 6`. -/
theorem exists_intrinsicSlater_unitSimplex_witness_fin2 :
    let X : Set (Fin 2 → ℝ) := unitSimplex (Fin 2)
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2
    let g : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ (x 0) ^ 2 - 1 / 16
    let h : Empty → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := Empty.elim
    let xHat : Fin 2 → ℝ := ![1 / 8, 7 / 8]
    interior X = ∅ ∧ Convex ℝ X ∧ ConvexOn ℝ X f ∧ (∀ i, ConvexOn ℝ X (g i)) ∧
      xHat ∈ intrinsicInterior ℝ X ∧ (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0) ∧
      sInf (f '' convexProgramFeasible X g h) = 9 / 8 ∧
      ∃ (lam : Fin 1 → ℝ) (mu : Empty → ℝ), (∀ i, 0 ≤ lam i) ∧
        (∀ x ∈ X, 9 / 8 ≤ convexProgramLagrangian f g h x lam mu) ∧
        sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X) = 9 / 8 := by
  intro X f g h xHat
  have hX_conv : Convex ℝ X := convex_unitSimplex (Fin 2)
  have hinterior_empty : interior X = ∅ :=
    interior_empty_of_shift0 fun x δ hδ hx hy ↦ by
      have hysum : (if (0 : Fin 2) = 0 then x 0 + δ else x 1) +
          (if (1 : Fin 2) = 0 then x 0 + δ else x 1) = 1 := by
        simpa [Fin.sum_univ_two] using (mem_unitSimplex_iff.mp hy).2
      have hxsum : x 0 + x 1 = 1 := by
        simpa [Fin.sum_univ_two] using (mem_unitSimplex_iff.mp hx).2
      simp only [↓reduceIte, Fin.isValue, one_ne_zero] at hysum
      linarith
  have hf_conv : ConvexOn ℝ X f :=
    (convexOn_affine_sub_sq hX_conv 0 1).add (convexOn_affine_sub_sq hX_conv 1 0 |>.congr
      fun _ _ ↦ by simp)
  have hg_conv : ∀ i : Fin 1, ConvexOn ℝ X (g i) := fun _ ↦
    ((convexOn_affine_sub_sq hX_conv 0 0).congr fun _ _ ↦ by simp).add
      (convexOn_const _ hX_conv)
  have hxHat_int : xHat ∈ intrinsicInterior ℝ X :=
    mem_intrinsicInterior_unitSimplex_of_pos
      (Fin.forall_fin_two.2 ⟨by norm_num [xHat], by norm_num [xHat]⟩)
      (by simp [xHat, Fin.sum_univ_two]; norm_num)
  have hxHat_neg : ∀ i : Fin 1, g i xHat < 0 := fun _ ↦ by norm_num [g, xHat]
  have hxHat_eq : ∀ j : Empty, h j xHat = 0 := fun j ↦ j.elim
  let xStar : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hxStar_feas : xStar ∈ convexProgramFeasible X g h := by
    refine ⟨mem_unitSimplex_iff.mpr
        ⟨Fin.forall_fin_two.2 ⟨by norm_num [xStar], by norm_num [xStar]⟩,
          by simp [xStar, Fin.sum_univ_two]; norm_num⟩,
      fun _ ↦ by norm_num [g, xStar], fun j ↦ j.elim⟩
  have hfxStar : f xStar = 9 / 8 := by norm_num [f, xStar]
  have hpStar_ge : ∀ y ∈ convexProgramFeasible X g h, 9 / 8 ≤ f y := by
    intro y hy
    have hysum : y 0 + y 1 = 1 := by
      simpa [Fin.sum_univ_two] using (mem_unitSimplex_iff.mp hy.1).2
    have hy1 : y 1 = 1 - y 0 := by linarith
    have hy0_nonneg : 0 ≤ y 0 := (mem_unitSimplex_iff.mp hy.1).1 0
    have hprod : (y 0 - 1 / 4) * (y 0 + 1 / 4) ≤ 0 := by
      have hid : (y 0 - 1 / 4) * (y 0 + 1 / 4) = g 0 y := by dsimp only [g]; ring
      rw [hid]; exact hy.2.1 0
    have hy0_le : y 0 ≤ 1 / 4 := by nlinarith
    have _h1y0 : 3 / 4 ≤ 1 - y 0 := by linarith
    calc (9 / 8 : ℝ) = 2 * (3 / 4) ^ 2 := by norm_num
      _ ≤ 2 * (1 - y 0) ^ 2 := by nlinarith
      _ = (y 0 - 1) ^ 2 + (y 1) ^ 2 := by rw [hy1]; ring
  have hpStar : sInf (f '' convexProgramFeasible X g h) = 9 / 8 :=
    le_antisymm (csInf_le ⟨9 / 8, fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hpStar_ge y hy⟩
      ⟨xStar, hxStar_feas, hfxStar⟩)
      (le_csInf ⟨f xStar, mem_image_of_mem f hxStar_feas⟩
        fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hpStar_ge y hy)
  have hbdd : BddBelow (f '' convexProgramFeasible X g h) :=
    ⟨9 / 8, fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hpStar_ge y hy⟩
  obtain ⟨lam, mu, hlam, hlower, heq⟩ := exists_dual_eq_sInf_of_intrinsicSlater
    ⟨xHat, intrinsicInterior_subset hxHat_int⟩ hX_conv hf_conv hg_conv
    ⟨xHat, hxHat_int, hxHat_neg, hxHat_eq⟩ hbdd
  rw [hpStar] at hlower heq
  exact ⟨hinterior_empty, hX_conv, hf_conv, hg_conv, hxHat_int, hxHat_neg, hxHat_eq,
    hpStar, lam, mu, hlam, hlower, heq⟩

/-- **Nontrivial affine-slice equality witness on `Fin 2 → ℝ` (`interior X = ∅`)**:
minimizing `f x = (x 0 - 3) ^ 2 + (x 1) ^ 2` over the 1-dimensional diagonal subspace
`X = {x | x 0 = x 1}` subject to `g 0 x = (x 0) ^ 2 - 4 ≤ 0` and `h 0 x = x 0 + x 1 - 2 = 0`
has `interior X = ∅`, satisfies intrinsic Slater at `![1, 1] ∈ intrinsicInterior ℝ X`, has
primal optimal value `5`, and attains strong duality with nontrivial equality multiplier `mu 0 = 1`.
-/
theorem exists_intrinsicSlater_affineSlice_eq_witness_fin2 :
    let X : Set (Fin 2 → ℝ) := {x | x 0 = x 1}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - 3) ^ 2 + (x 1) ^ 2
    let g : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ (x 0) ^ 2 - 4
    let h : Fin 1 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
      fun _ ↦ {
        toFun := fun x ↦ x 0 + x 1 - 2
        linear := (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) +
          (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, Pi.add_apply, LinearMap.add_apply, LinearMap.proj_apply]
          ring }
    let xHat : Fin 2 → ℝ := ![1, 1]
    interior X = ∅ ∧ Convex ℝ X ∧ ConvexOn ℝ X f ∧ (∀ i, ConvexOn ℝ X (g i)) ∧
      xHat ∈ intrinsicInterior ℝ X ∧ (∀ i, g i xHat < 0) ∧ (∀ j, h j xHat = 0) ∧
      sInf (f '' convexProgramFeasible X g h) = 5 ∧
      ∃ (lam : Fin 1 → ℝ) (mu : Fin 1 → ℝ), (∀ i, 0 ≤ lam i) ∧
        (∀ x ∈ X, 5 ≤ convexProgramLagrangian f g h x lam mu) ∧
        sInf ((fun x ↦ convexProgramLagrangian f g h x lam mu) '' X) = 5 := by
  intro X f g h xHat
  let A_diag : AffineSubspace ℝ (Fin 2 → ℝ) :=
    { carrier := X
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        change c * (p₁ 0 - p₂ 0) + p₃ 0 = c * (p₁ 1 - p₂ 1) + p₃ 1
        have h1 : p₁ 0 = p₁ 1 := hp₁
        have h2 : p₂ 0 = p₂ 1 := hp₂
        have h3 : p₃ 0 = p₃ 1 := hp₃
        rw [h1, h2, h3] }
  have hX_conv : Convex ℝ X := A_diag.convex
  have hinterior_empty : interior X = ∅ :=
    interior_empty_of_shift0 fun x δ hδ hx hy ↦ by
      have hyeq : (if (0 : Fin 2) = 0 then x 0 + δ else x 1) =
          (if (1 : Fin 2) = 0 then x 0 + δ else x 1) := hy
      have hxeq : x 0 = x 1 := hx
      simp only [↓reduceIte, Fin.isValue, one_ne_zero] at hyeq
      linarith
  have hf_conv : ConvexOn ℝ X f :=
    (convexOn_affine_sub_sq hX_conv 0 3).add ((convexOn_affine_sub_sq hX_conv 1 0).congr
      fun _ _ ↦ by simp)
  have hg_conv : ∀ i : Fin 1, ConvexOn ℝ X (g i) := fun _ ↦
    ((convexOn_affine_sub_sq hX_conv 0 0).congr fun _ _ ↦ by simp).add
      (convexOn_const _ hX_conv)
  have hspan_le : affineSpan ℝ X ≤ A_diag := affineSpan_le.2 fun _ hx ↦ hx
  have hxHat_X : xHat ∈ X := by simp [X, xHat]
  have hxHat_int : xHat ∈ intrinsicInterior ℝ X := by
    rw [mem_intrinsicInterior]
    refine ⟨⟨xHat, subset_affineSpan ℝ X hxHat_X⟩, ?_, rfl⟩
    have huniv : (Subtype.val : affineSpan ℝ X → Fin 2 → ℝ) ⁻¹' X = Set.univ := by
      ext y; simp only [mem_preimage, mem_univ, iff_true]; exact hspan_le y.2
    rw [huniv, interior_univ]; trivial
  have hxHat_neg : ∀ i : Fin 1, g i xHat < 0 := fun _ ↦ by norm_num [g, xHat]
  have hxHat_eq : ∀ j : Fin 1, h j xHat = 0 := fun _ ↦ by
    simp only [h, AffineMap.coe_mk]; norm_num [xHat]
  have hfeas_eq : convexProgramFeasible X g h = {xHat} := by
    ext y
    refine ⟨fun ⟨hyX, _, hyh⟩ ↦ ?_, ?_⟩
    · have hy01 : y 0 = y 1 := hyX
      have hy_sum : y 0 + y 1 - 2 = 0 := hyh 0
      ext i; fin_cases i <;> simp [xHat] <;> linarith
    · rintro rfl
      exact ⟨hxHat_X, fun i ↦ (hxHat_neg i).le, hxHat_eq⟩
  have hpStar : sInf (f '' convexProgramFeasible X g h) = 5 := by
    rw [hfeas_eq, image_singleton, csInf_singleton]
    norm_num [f, xHat]
  have hlower : ∀ x ∈ X, 5 ≤ convexProgramLagrangian f g h x (fun _ ↦ 0) (fun _ ↦ 1) := by
    intro x hx
    have hx01 : x 0 = x 1 := hx
    rw [convexProgramLagrangian_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_mul, add_zero,
      one_mul, f, h, AffineMap.coe_mk]
    have hid : (x 0 - 3) ^ 2 + (x 1) ^ 2 + (x 0 + x 1 - 2) = 5 + 2 * (x 0 - 1) ^ 2 := by
      rw [hx01]; ring
    linarith [sq_nonneg (x 0 - 1)]
  refine ⟨hinterior_empty, hX_conv, hf_conv, hg_conv, hxHat_int, hxHat_neg, hxHat_eq,
    hpStar, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ le_rfl, hlower, ?_⟩
  have hL_xHat : convexProgramLagrangian f g h xHat (fun _ ↦ 0) (fun _ ↦ 1) = 5 := by
    rw [convexProgramLagrangian_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_mul, add_zero,
      one_mul, f, h, AffineMap.coe_mk]
    norm_num [xHat]
  exact le_antisymm
    (csInf_le ⟨5, fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hlower x hx⟩ ⟨xHat, hxHat_X, hL_xHat⟩)
    (le_csInf ⟨5, ⟨xHat, hxHat_X, hL_xHat⟩⟩ fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hlower x hx)

/-- **Sharpness counterexample on `Fin 2 → ℝ` failing intrinsic Slater with positive duality gap
`1 > 0`**: on `X = {p | 0 < p 1}` with `f p = (p 0 - 1) ^ 2` and `g 0 p = (p 0) ^ 2 / p 1`,
the program is convex with nonempty feasible set `{p | p 0 = 0 ∧ 0 < p 1}` and primal value
`p* = 1`, yet `HasIntrinsicSlater X g Empty.elim` fails and every dual lower bound is `≤ 0`,
producing a strict duality gap `p* - d* = 1 - 0 = 1 > 0` and dual non-attainment. -/
theorem exists_dualityGap_without_intrinsicSlater_fin2 :
    let X : Set (Fin 2 → ℝ) := {p | 0 < p 1}
    let f : (Fin 2 → ℝ) → ℝ := fun p ↦ (p 0 - 1) ^ 2
    let g : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ p ↦ (p 0) ^ 2 / p 1
    let h : Empty → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := Empty.elim
    X.Nonempty ∧ Convex ℝ X ∧ ConvexOn ℝ X f ∧ (∀ i, ConvexOn ℝ X (g i)) ∧
      (convexProgramFeasible X g h).Nonempty ∧ ¬ HasIntrinsicSlater X g h ∧
      sInf (f '' convexProgramFeasible X g h) = 1 ∧
      sSup {v : ℝ | ∃ (lam : Fin 1 → ℝ) (mu : Empty → ℝ), (∀ i, 0 ≤ lam i) ∧
        ∀ x ∈ X, v ≤ convexProgramLagrangian f g h x lam mu} = 0 ∧
      ¬ ∃ (lam : Fin 1 → ℝ) (mu : Empty → ℝ), (∀ i, 0 ≤ lam i) ∧
        ∀ x ∈ X, 1 ≤ convexProgramLagrangian f g h x lam mu := by
  intro X f g h
  have hX_ne : X.Nonempty := ⟨![0, 1], by norm_num [X]⟩
  have hX_conv : Convex ℝ X := by
    intro p hp q hq a b ha hb hab
    have hp1 : 0 < p 1 := hp
    have hq1 : 0 < q 1 := hq
    change 0 < a * p 1 + b * q 1
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hq1
    · nlinarith [mul_pos ha_pos hp1, mul_nonneg hb (le_of_lt hq1)]
  have hf_conv : ConvexOn ℝ X f := convexOn_affine_sub_sq hX_conv 0 1
  have hg_conv : ∀ i : Fin 1, ConvexOn ℝ X (g i) := fun _ ↦ by
    refine ⟨hX_conv, fun p hp q hq a b ha hb hab ↦ ?_⟩
    have hp1 : 0 < p 1 := hp
    have hq1 : 0 < q 1 := hq
    have hden : 0 < a * p 1 + b * q 1 := hX_conv hp hq ha hb hab
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_le_iff₀ hden]
    have hnum_le : (a * p 0 + b * q 0) ^ 2 ≤
        (a * p 1 + b * q 1) * (a * ((p 0) ^ 2 / p 1) + b * ((q 0) ^ 2 / q 1)) := by
      have hb_eq : b = 1 - a := by linarith
      have h1a_nonneg : 0 ≤ 1 - a := by linarith
      subst hb_eq
      have hid : (a * p 1 + (1 - a) * q 1) *
          (a * ((p 0) ^ 2 / p 1) + (1 - a) * ((q 0) ^ 2 / q 1)) -
          (a * p 0 + (1 - a) * q 0) ^ 2 =
          a * (1 - a) * (p 0 * q 1 - q 0 * p 1) ^ 2 / (p 1 * q 1) := by
        field_simp; ring
      have hnonneg : 0 ≤ a * (1 - a) * (p 0 * q 1 - q 0 * p 1) ^ 2 / (p 1 * q 1) := by
        positivity
      linarith
    linarith
  have hfeas_ne : (convexProgramFeasible X g h).Nonempty :=
    ⟨![0, 1], by norm_num [X], fun _ ↦ by norm_num [g], fun j ↦ j.elim⟩
  have hnot_slater : ¬ HasIntrinsicSlater X g h := by
    rintro ⟨xHat, hxHat_int, hxHat_neg, -⟩
    have hxHat_X : xHat ∈ X := intrinsicInterior_subset hxHat_int
    have hg_nonneg : 0 ≤ g 0 xHat := div_nonneg (sq_nonneg _) (le_of_lt hxHat_X)
    linarith [hxHat_neg 0]
  have hf_on_feas : ∀ p ∈ convexProgramFeasible X g h, f p = 1 := by
    intro p ⟨hpX, hpg, _⟩
    have hp1 : 0 < p 1 := hpX
    have hp0_sq : (p 0) ^ 2 ≤ 0 := (div_nonpos_iff.1 (hpg 0)).elim
      (fun ⟨_, h2⟩ ↦ absurd h2 (not_le_of_gt hp1)) (fun ⟨h1, _⟩ ↦ h1)
    have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0)]
    simp [f, hp0]
  have hpStar : sInf (f '' convexProgramFeasible X g h) = 1 := by
    have himg : f '' convexProgramFeasible X g h = {1} := by
      ext y
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨p, hp, rfl⟩; exact hf_on_feas p hp
      · rw [mem_singleton_iff.1 hy]
        exact ⟨![0, 1], ⟨by norm_num [X], fun _ ↦ by norm_num [g], fun j ↦ j.elim⟩,
          by norm_num [f]⟩
    rw [himg, csInf_singleton]
  set D : Set ℝ := {v : ℝ | ∃ (lam : Fin 1 → ℝ) (mu : Empty → ℝ), (∀ i, 0 ≤ lam i) ∧
    ∀ x ∈ X, v ≤ convexProgramLagrangian f g h x lam mu}
  have hD_nonpos : ∀ v ∈ D, v ≤ 0 := by
    rintro v ⟨lam, mu, hlam, hv⟩
    by_contra! hv_pos
    let M : ℝ := (2 * lam 0 + 1) / v
    have hM_pos : 0 < M := div_pos (by linarith [hlam 0]) hv_pos
    let p : Fin 2 → ℝ := ![1, M]
    have hp_X : p ∈ X := hM_pos
    have hv_le := hv p hp_X
    have hL_val : convexProgramLagrangian f g h p lam mu = lam 0 / M := by
      simp [convexProgramLagrangian_apply, f, g, p, div_eq_mul_inv]
    rw [hL_val] at hv_le
    have hlt : lam 0 / M < v := by
      rw [div_lt_iff₀ hM_pos]
      have hmul : v * M = 2 * lam 0 + 1 := by dsimp only [M]; field_simp
      linarith [hlam 0]
    linarith
  have h0_mem : (0 : ℝ) ∈ D := by
    refine ⟨0, Empty.elim, fun _ ↦ le_rfl, fun x _ ↦ ?_⟩
    simp only [convexProgramLagrangian_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, Fintype.sum_empty, f]
    exact sq_nonneg _
  have hdStar : sSup D = 0 :=
    le_antisymm (csSup_le ⟨0, h0_mem⟩ hD_nonpos) (le_csSup ⟨0, hD_nonpos⟩ h0_mem)
  have hnot_attained : ¬ ∃ (lam : Fin 1 → ℝ) (mu : Empty → ℝ), (∀ i, 0 ≤ lam i) ∧
      ∀ x ∈ X, 1 ≤ convexProgramLagrangian f g h x lam mu := by
    rintro ⟨lam, mu, hlam, hv⟩
    have h1_mem : (1 : ℝ) ∈ D := ⟨lam, mu, hlam, hv⟩
    linarith [hD_nonpos 1 h1_mem]
  exact ⟨hX_ne, hX_conv, hf_conv, hg_conv, hfeas_ne, hnot_slater, hpStar, hdStar, hnot_attained⟩

end Witnesses

end Optimization
