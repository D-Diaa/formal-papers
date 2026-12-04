module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.MongeAmpere
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import PaperLib.Analysis.EllipticPDE.NonDivergence
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Uniformly Convex `C^k` Domains and Monge–Ampère Matrix Operators

This module defines uniformly convex `C^k` bounded domains in `ℝⁿ` (`n ≥ 1`), proves their
embeddings into `C^{2,α}` and `C^{1,1}` boundary-flattening domains, verifies positive and
negative domain examples, and introduces the coordinate-basis Monge–Ampère Hessian, determinant,
and cofactor matrix operators together with their algebraic, convexity, paraboloid, and spectral
uniform ellipticity properties. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.PDE.IsUniformlyConvexDomainOfClass`: uniformly convex bounded open domain in `ℝⁿ`
  (`n ≥ 1`) admitting a `C² ∩ C^k` uniformly convex defining function on a neighborhood of its
  closure.
* `PaperLib.PDE.mongeAmpereHessian`: `n × n` Euclidean Hessian matrix `D²u(x)` in the standard
  basis.
* `PaperLib.PDE.mongeAmpereDet`: Monge–Ampère Hessian determinant `det (∇²u(x))`.
* `PaperLib.PDE.mongeAmpereCofactor`: cofactor (adjugate) matrix `adjugate (D²u(x))`.

## Main results

* `PaperLib.PDE.IsUniformlyConvexDomainOfClass.isC2AlphaDomain`,
  `PaperLib.PDE.IsUniformlyConvexDomainOfClass.isC11Domain`: every uniformly convex `C^k` domain
  with `k ≥ 3` is a `C^{2,α}` domain for all `α ≤ 1` and hence a `C^{1,1}` domain.
* `PaperLib.PDE.isUniformlyConvexDomainOfClass_ball`,
  `PaperLib.PDE.not_isUniformlyConvexDomainOfClass_empty`,
  `PaperLib.PDE.not_isUniformlyConvexDomainOfClass_univ`,
  `PaperLib.PDE.not_isUniformlyConvexDomainOfClass_annulus`: Euclidean balls are uniformly convex
  of every class, whereas `∅`, `ℝⁿ`, and annuli fail the domain predicate.
* `PaperLib.PDE.mongeAmpereHessian_isSymm`, `PaperLib.PDE.mongeAmpereCofactor_isSymm`,
  `PaperLib.PDE.det_mongeAmpereHessian`, `PaperLib.PDE.det_mongeAmpereCofactor`,
  `PaperLib.PDE.mongeAmpereHessian_mul_cofactor`,
  `PaperLib.PDE.mongeAmpereCofactor_mul_hessian`, `PaperLib.PDE.mongeAmpereCofactor_posDef`,
  `PaperLib.PDE.dotProduct_mongeAmpereHessian_mulVec`,
  `PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn`: symmetry, determinant, adjugate,
  positivity, and convex-function semidefiniteness properties of `mongeAmpereHessian` and
  `mongeAmpereCofactor`.
* `PaperLib.PDE.mongeAmpereHessian_mongeAmpereParaboloid`,
  `PaperLib.PDE.mongeAmpereDet_mongeAmpereParaboloid`,
  `PaperLib.PDE.mongeAmpereCofactor_mongeAmpereParaboloid`,
  `PaperLib.PDE.mongeAmpereHessian_mongeAmpereBowl`,
  `PaperLib.PDE.mongeAmpereDet_mongeAmpereBowl`,
  `PaperLib.PDE.mongeAmpereCofactor_mongeAmpereBowl`: explicit evaluations on quadratic
  paraboloids and radial Dirichlet bowls.
* `PaperLib.PDE.uniformlyEllipticOn_hessian_and_cofactor_of_bounds`: quantitative uniform
  ellipticity of both `mongeAmpereHessian u` and `mongeAmpereCofactor u` from Hessian upper
  bounds and a positive determinant lower bound.

## References

* L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloquium Publications
  **43**, American Mathematical Society, 1995, `doi:10.1090/coll/043`.
* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second-order
  elliptic equations I. Monge–Ampère equation*, Comm. Pure Appl. Math. **37** (1984), no. 3,
  369–402, `doi:10.1002/cpa.3160370306`.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, `doi:10.4171/170`, `ISBN 978-3-03719-170-5`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001, `doi:10.1007/978-3-642-61798-0`.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, Progress in Nonlinear Differential Equations and
  Their Applications **44**, Birkhäuser Boston, 2001, `doi:10.1007/978-1-4612-0195-3`,
  `ISBN 978-0-8176-4177-1`.
* N. S. Trudinger and X.-J. Wang, *Boundary regularity for the Monge–Ampère and affine maximal
  surface equations*, Ann. of Math. (2) **167** (2008), no. 3, 993–1028,
  `doi:10.4007/annals.2008.167.993`.

## Tags

Monge–Ampère equation, uniformly convex domain, Hessian matrix, cofactor matrix,
uniform ellipticity
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open TauCeti (mongeAmpereBowl mongeAmpereBowl_apply mongeAmpereBowl_eq_mongeAmpereParaboloid
  mongeAmpereParaboloid contDiff_mongeAmpereParaboloid gradient_mongeAmpereParaboloid
  fderiv_gradient_mongeAmpereParaboloid det_fderiv_gradient_mongeAmpereParaboloid)
open TauCeti.PDE (IsC11Domain IsC2AlphaDomain isC2AlphaDomain_iff
  UniformlyEllipticOn uniformlyEllipticOn_iff)
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

/-! ### Analytic helpers -/

section Helpers

/-- Householder orthogonal reflection sending a unit vector `u` to a unit vector `w`. -/
private lemma exists_linearIsometryEquiv_map_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : ∃ R : E ≃ₗᵢ[ℝ] E, R u = w := by
  by_cases huw : u = w
  · exact ⟨LinearIsometryEquiv.refl ℝ E, huw⟩
  let a : E := u - w
  have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huw)
  let f : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]; congr 2; ring }
  have hinv : ∀ x : E, f (f x) = x := fun x ↦ by
    have hinner : ⟪a, f x⟫_ℝ = -⟪a, x⟫_ℝ := by
      change ⟪a, x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a⟫_ℝ = -⟪a, x⟫_ℝ
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ha_ne]; ring
    change f x - (2 * ⟪a, f x⟫_ℝ / ‖a‖ ^ 2) • a = x
    rw [hinner, show 2 * -⟪a, x⟫_ℝ / ‖a‖ ^ 2 = -(2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) by ring, neg_smul,
      sub_neg_eq_add]
    exact sub_add_cancel x _
  have hnorm : ∀ x : E, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x a, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ha_ne]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  refine ⟨LinearIsometryEquiv.mk
    { toLinearMap := f, invFun := f, left_inv := hinv, right_inv := hinv } hnorm, ?_⟩
  change u - (2 * ⟪a, u⟫_ℝ / ‖a‖ ^ 2) • a = w
  have hnum : 2 * ⟪a, u⟫_ℝ = ‖a‖ ^ 2 := by
    dsimp only [a]
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hw, real_inner_comm w u]
    ring
  rw [hnum, div_self (pow_ne_zero 2 ha_ne), one_smul]; dsimp only [a]; abel

/-- A `C³` map on an open set containing `closedBall x r` has `α`-Hölder second Fréchet
derivative on `ball x r` for every `α ≤ 1`. -/
private lemma exists_holderOnWith_iteratedFDeriv_two_ball_of_contDiffOn_three
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} {x : E} {r : ℝ} {α : ℝ≥0}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 3 f s) (hsub : closedBall x r ⊆ s) (hα : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 f) (ball x r) := by
  have hf2 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 f) s := fun y hy ↦ by
    have h3 : ContDiffAt ℝ (1 + 2 : ℕ) f y := by simpa using hf.contDiffAt (hs.mem_nhds hy)
    exact (h3.iteratedFDeriv_right (m := 1) le_rfl).contDiffWithinAt
  have hcont : ContinuousOn (fun y ↦ ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) y‖) (closedBall x r) :=
    ((hf2.fderiv_of_isOpen hs (m := 0) (by norm_num)).continuousOn.mono hsub).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hcont
  have hL : LipschitzOnWith M.toNNReal (iteratedFDeriv ℝ 2 f) (ball x r) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hf2.contDiffAt (hs.mem_nhds (hsub (ball_subset_closedBall hy)))).differentiableAt
        one_ne_zero)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        have hle : ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) y‖ ≤ M :=
          (le_abs_self _).trans (by
            have hb := hM y (ball_subset_closedBall hy)
            rwa [Real.norm_eq_abs] at hb)
        exact hle.trans (Real.le_coe_toNNReal M))
      (convex_ball x r)
  refine ⟨M.toNNReal * ((2 * r).toNNReal) ^ ((1 : ℝ≥0) - α : ℝ),
    hL.holderOnWith.of_le (D := (2 * r).toNNReal) (fun y hy z hz ↦ ?_) hα⟩
  have hdist : dist y z ≤ 2 * r := by
    have := dist_triangle y x z; rw [dist_comm x z] at this
    linarith [(mem_ball.mp hy).le, (mem_ball.mp hz).le]
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hdist.trans (Real.le_coe_toNNReal _))

/-- Shrinking a local diffeomorphism `(U, V, Φ, Ψ)` around `x₀ ∈ U` into open sub-neighborhoods
contained in `ball x₀ r` and `ball (Φ x₀) s`. -/
private lemma shrink_local_chart
    {E : Type*} [NormedAddCommGroup E] {U V : Set E} {Φ Ψ : E → E} {x₀ : E} {r s : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hr : 0 < r) (hs : 0 < s)
    (hsubU : ball x₀ r ⊆ U) (hsubV : ball (Φ x₀) s ⊆ V)
    (hΦc : ContinuousOn Φ U) (hΨc : ContinuousOn Ψ V)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) :
    ∃ U' V' : Set E, IsOpen U' ∧ IsOpen V' ∧ x₀ ∈ U' ∧ U' ⊆ ball x₀ r ∧ V' ⊆ ball (Φ x₀) s ∧
      MapsTo Φ U' V' ∧ MapsTo Ψ V' U' ∧ LeftInvOn Ψ Φ U' ∧ RightInvOn Ψ Φ V' := by
  let U' : Set E := ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) s
  let V' : Set E := ball (Φ x₀) s ∩ Ψ ⁻¹' U'
  have hU'_open : IsOpen U' := by
    rw [show U' = ball x₀ r ∩ (U ∩ Φ ⁻¹' ball (Φ x₀) s) from
      Subset.antisymm (fun _ hx ↦ ⟨hx.1, hsubU hx.1, hx.2⟩) (fun _ hx ↦ ⟨hx.1, hx.2.2⟩)]
    exact isOpen_ball.inter (hΦc.isOpen_inter_preimage hU isOpen_ball)
  have hV'_open : IsOpen V' := by
    rw [show V' = ball (Φ x₀) s ∩ (V ∩ Ψ ⁻¹' U') from
      Subset.antisymm (fun _ hy ↦ ⟨hy.1, hsubV hy.1, hy.2⟩) (fun _ hy ↦ ⟨hy.1, hy.2.2⟩)]
    exact isOpen_ball.inter (hΨc.isOpen_inter_preimage hV hU'_open)
  exact ⟨U', V', hU'_open, hV'_open, ⟨mem_ball_self hr, mem_ball_self hs⟩,
    inter_subset_left, inter_subset_left,
    fun x hx ↦ ⟨hx.2, by simpa [Set.mem_preimage, hL (hsubU hx.1)] using hx⟩,
    fun _ hy ↦ hy.2, hL.mono (inter_subset_left.trans hsubU),
    hR.mono (inter_subset_left.trans hsubV)⟩

end Helpers

/-! ### Section 1: Uniformly convex `C^k` bounded domains -/

section UniformlyConvexDomains

/-- A bounded nonempty open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is uniformly convex of class `C^k`
if it admits an open neighborhood `W ⊇ closure Ω`, a `C²` and `C^k` defining function `ρ : ℝⁿ → ℝ`
on `W`, and a uniform convexity constant `c > 0` such that `Ω = {x ∈ W | ρ x < 0}`, `ρ = 0` and
`∇ ρ ≠ 0` on `frontier Ω`, and `c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ` for all `x ∈ W` and
`v ∈ ℝⁿ`. -/
@[expose] def IsUniformlyConvexDomainOfClass {n : ℕ} (k : WithTop ℕ∞)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < n ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 ρ W ∧ ContDiffOn ℝ k ρ W ∧ 0 < c ∧
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) ∧
      (∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)

/-- Unfolding equality for `PaperLib.PDE.IsUniformlyConvexDomainOfClass`. -/
theorem isUniformlyConvexDomainOfClass_def {n : ℕ} (k : WithTop ℕ∞)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyConvexDomainOfClass k Ω =
      (0 < n ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧
        ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
          IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 ρ W ∧ ContDiffOn ℝ k ρ W ∧ 0 < c ∧
          (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
          (∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) ∧
          (∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
            c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)) := by
  rw [IsUniformlyConvexDomainOfClass]

/-- Logical equivalence characterization of `PaperLib.PDE.IsUniformlyConvexDomainOfClass`. -/
theorem isUniformlyConvexDomainOfClass_iff {n : ℕ} (k : WithTop ℕ∞)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyConvexDomainOfClass k Ω ↔
      0 < n ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧
        ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
          IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 ρ W ∧ ContDiffOn ℝ k ρ W ∧ 0 < c ∧
          (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
          (∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) ∧
          (∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
            c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) := by
  rw [IsUniformlyConvexDomainOfClass]

/-- A uniformly convex `C^k` domain lies in positive dimension `n ≥ 1`. -/
theorem IsUniformlyConvexDomainOfClass.dim_pos {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) : 0 < n := hΩ.1

/-- A uniformly convex `C^k` domain is open. -/
theorem IsUniformlyConvexDomainOfClass.isOpen {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) : IsOpen Ω :=
  hΩ.2.1

/-- A uniformly convex `C^k` domain is bounded. -/
theorem IsUniformlyConvexDomainOfClass.isBounded {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) :
    Bornology.IsBounded Ω := hΩ.2.2.1

/-- A uniformly convex `C^k` domain is nonempty. -/
theorem IsUniformlyConvexDomainOfClass.nonempty {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) : Ω.Nonempty :=
  hΩ.2.2.2.1

/-- A uniformly convex `C^k` domain is convex. -/
theorem IsUniformlyConvexDomainOfClass.convex {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) :
    Convex ℝ Ω := hΩ.2.2.2.2.1

/-- The closure of a uniformly convex `C^k` domain is compact. -/
theorem IsUniformlyConvexDomainOfClass.isCompact_closure {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) :
    IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure

/-- Monotonicity of `IsUniformlyConvexDomainOfClass` in the smoothness order `k`. -/
theorem IsUniformlyConvexDomainOfClass.of_le {n : ℕ} {k k' : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) (hk : k' ≤ k) :
    IsUniformlyConvexDomainOfClass k' Ω := by
  obtain ⟨hn, ho, hb, hne, hc, W, ρ, c, hW, hcl, hρ2, hρk, hcp, hs, hfr, hh⟩ := hΩ
  exact ⟨hn, ho, hb, hne, hc, W, ρ, c, hW, hcl, hρ2, hρk.of_le hk, hcp, hs, hfr, hh⟩

/-- Every uniformly convex `C^k` domain with `k ≥ 3` is a `C^{2,α}` domain for all `α ≤ 1`,
constructed directly from its defining function via the `C³` inverse function theorem. -/
theorem IsUniformlyConvexDomainOfClass.isC2AlphaDomain {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω)
    (hk : (3 : WithTop ℕ∞) ≤ k) {α : ℝ≥0} (hα : α ≤ 1) :
    IsC2AlphaDomain hΩ.dim_pos Ω α := by
  obtain ⟨hn, hopen, hbdd, hne, -, W, ρ, -, hW, hcl, -, hρk, -, hsign, hfr, -⟩ := hΩ
  have hρ3 : ContDiffOn ℝ 3 ρ W := hρk.of_le hk
  rw [isC2AlphaDomain_iff]
  refine ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
  have hx₀W : x₀ ∈ W := hcl (frontier_subset_closure hx₀)
  let g : EuclideanSpace ℝ (Fin n) := ∇ ρ x₀
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (hfr x₀ hx₀).2
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hu_norm : ‖-(‖g‖⁻¹ • g)‖ = 1 := by
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg_pos.ne']
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_unit hu_norm he₀_norm
  have hR_coord : ∀ v : EuclideanSpace ℝ (Fin n), R v ⟨0, hn⟩ = -(‖g‖⁻¹ * ⟪g, v⟫_ℝ) := fun v ↦ by
    have hsymm : R.symm e₀ = -(‖g‖⁻¹ • g) :=
      R.injective (by rw [R.apply_symm_apply, hR])
    have h1 : ⟪R v, e₀⟫_ℝ = ⟪v, R.symm e₀⟫_ℝ := by
      simpa [R.apply_symm_apply] using R.inner_map_map v (R.symm e₀)
    rw [show R v ⟨0, hn⟩ = ⟪R v, e₀⟫_ℝ by simp [e₀, EuclideanSpace.inner_single_right], h1,
      hsymm, inner_neg_right, real_inner_smul_right, real_inner_comm]
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ R (x - x₀) + (-(‖g‖⁻¹ * ρ x) - (R (x - x₀)) ⟨0, hn⟩) • e₀
  let p₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hΦ_cd3 : ContDiffOn ℝ 3 Φ W := by
    have hlin : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ R (x - x₀)) :=
      R.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    have hsc : ContDiffOn ℝ 3 (fun x ↦ -(‖g‖⁻¹ * ρ x) - p₀ (R (x - x₀))) W :=
      ((contDiffOn_const.mul hρ3).neg).sub ((p₀.contDiff.comp hlin).of_le le_top).contDiffOn
    exact (hlin.of_le le_top).contDiffOn.add (hsc.smul contDiffOn_const)
  have hΦ_at : ContDiffAt ℝ 3 Φ x₀ := hΦ_cd3.contDiffAt (hW.mem_nhds hx₀W)
  have hΦ_fderiv : HasFDerivAt Φ R.toContinuousLinearEquiv.toContinuousLinearMap x₀ := by
    have h1 : HasFDerivAt (fun x ↦ R (x - x₀)) R.toContinuousLinearMap x₀ :=
      (R.toContinuousLinearMap.hasFDerivAt.comp x₀
        ((hasFDerivAt_id x₀).sub_const x₀)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have h2 : HasFDerivAt (fun x ↦ -(‖g‖⁻¹ * ρ x))
        (-(‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g))) x₀ := by
      have hρd := (hρ3.contDiffAt (hW.mem_nhds hx₀W)).differentiableAt (by norm_num)
      exact ((hasGradientAt_iff_hasFDerivAt.mp hρd.hasGradientAt).const_mul ‖g‖⁻¹).neg
    have hdiff0 : -(‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g)) -
        p₀.comp R.toContinuousLinearMap = 0 := by
      ext v
      simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        zero_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      change -(‖g‖⁻¹ * ⟪g, v⟫_ℝ) - R v ⟨0, hn⟩ = 0; rw [hR_coord v, sub_self]
    refine (h1.add ((h2.sub (p₀.hasFDerivAt.comp x₀ h1)).smul_const e₀)).congr_fderiv ?_
    ext v; simp [hdiff0]
  let e := hΦ_at.toOpenPartialHomeomorph Φ hΦ_fderiv (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hx₀_src : x₀ ∈ e.source := hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_fderiv (by norm_num)
  have hΦx₀_tgt : Φ x₀ ∈ e.target :=
    hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_fderiv (by norm_num)
  obtain ⟨V₀, hV₀_sub, hV₀_open, hΦx₀_V₀⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds hΦx₀_tgt)
      ((hΦ_at.to_localInverse hΦ_fderiv (by norm_num)).eventually (by norm_num)))
  have hΨ_cd3 : ContDiffOn ℝ 3 e.symm V₀ := fun y hy ↦ (hV₀_sub hy).2.contDiffWithinAt
  obtain ⟨r₁, hr₁, hBr₁⟩ := Metric.isOpen_iff.mp (hW.inter e.open_source) x₀ ⟨hx₀W, hx₀_src⟩
  obtain ⟨s₁, hs₁, hBs₁⟩ := Metric.isOpen_iff.mp hV₀_open (Φ x₀) hΦx₀_V₀
  have hcr : closedBall x₀ (r₁ / 2) ⊆ W ∩ e.source :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hBr₁
  have hcs : closedBall (Φ x₀) (s₁ / 2) ⊆ V₀ :=
    (closedBall_subset_ball (half_lt_self hs₁)).trans hBs₁
  obtain ⟨K₁, hK₁⟩ := exists_holderOnWith_iteratedFDeriv_two_ball_of_contDiffOn_three
    hW hΦ_cd3 (hcr.trans inter_subset_left) hα
  obtain ⟨K₂, hK₂⟩ := exists_holderOnWith_iteratedFDeriv_two_ball_of_contDiffOn_three
    hV₀_open hΨ_cd3 hcs hα
  obtain ⟨U', V', hU', hV', hx₀U', hU'sub, hV'sub, hΦ', hΨ', hL', hR'⟩ :=
    shrink_local_chart e.open_source e.open_target (half_pos hr₁) (half_pos hs₁)
      (ball_subset_closedBall.trans (hcr.trans inter_subset_right))
      (ball_subset_closedBall.trans (hcs.trans (hV₀_sub.trans inter_subset_left)))
      e.continuousOn e.symm.continuousOn e.leftInvOn e.rightInvOn
  refine ⟨U', V', Φ, e.symm, max K₁ K₂, hU', hV', hx₀U', hΦ', hΨ', hL', hR',
    (hΦ_cd3.of_le (by norm_num)).mono
      (hU'sub.trans (ball_subset_closedBall.trans (hcr.trans inter_subset_left))),
    (hΨ_cd3.of_le (by norm_num)).mono (hV'sub.trans (ball_subset_closedBall.trans hcs)),
    (hK₁.mono hU'sub).mono_const (le_max_left K₁ K₂),
    (hK₂.mono hV'sub).mono_const (le_max_right K₁ K₂), fun x hx ↦ ?_⟩
  rw [hsign x (hcr (ball_subset_closedBall (hU'sub hx))).1,
    show Φ x ⟨0, hn⟩ = -(‖g‖⁻¹ * ρ x) by simp [Φ, e₀], neg_pos]
  exact ⟨fun h ↦ mul_neg_of_pos_of_neg (inv_pos.mpr hg_pos) h,
    fun h ↦ by nlinarith [inv_pos.mpr hg_pos]⟩

/-- Every uniformly convex `C^k` domain with `k ≥ 3` is a `C^{1,1}` domain. -/
theorem IsUniformlyConvexDomainOfClass.isC11Domain {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω)
    (hk : (3 : WithTop ℕ∞) ≤ k) : IsC11Domain hΩ.dim_pos Ω :=
  (hΩ.isC2AlphaDomain hk (le_refl 1)).isC11Domain

/-- Every open Euclidean ball `ball x₀ R ⊆ ℝⁿ` (`n ≥ 1`, `R > 0`) is a uniformly convex domain
of every class `k : WithTop ℕ∞`. -/
theorem isUniformlyConvexDomainOfClass_ball {n : ℕ} (hn : 0 < n) (k : WithTop ℕ∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsUniformlyConvexDomainOfClass k (ball x₀ R) := by
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := mongeAmpereBowl 1 x₀ R
  have hρ_eq : ρ = mongeAmpereParaboloid 1 x₀ 0 (-(1 / 2 * R ^ 2)) :=
    mongeAmpereBowl_eq_mongeAmpereParaboloid 1 x₀ R
  have hρ_cd : ContDiff ℝ ⊤ ρ := hρ_eq ▸ contDiff_mongeAmpereParaboloid 1 x₀ 0 _
  refine ⟨hn, isOpen_ball, isBounded_ball, ⟨x₀, mem_ball_self hR⟩, convex_ball x₀ R,
    univ, ρ, 1, isOpen_univ, subset_univ _, (hρ_cd.of_le le_top).contDiffOn,
    (hρ_cd.of_le le_top).contDiffOn, zero_lt_one, fun x _ ↦ ?_, fun x hx ↦ ?_, fun x _ v ↦ ?_⟩
  · simp only [ρ, mongeAmpereBowl_apply, mem_ball, dist_eq_norm, one_div]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (x - x₀)],
      fun h ↦ by nlinarith [norm_nonneg (x - x₀)]⟩
  · rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
    refine ⟨by simp [ρ, mongeAmpereBowl_apply, hx], ?_⟩
    rw [hρ_eq, gradient_mongeAmpereParaboloid]
    simp only [one_smul, map_zero, add_zero]
    intro h0; linarith [show ‖x - x₀‖ = 0 by rw [h0, norm_zero]]
  · rw [hρ_eq, fderiv_gradient_mongeAmpereParaboloid]; simp

/-- The empty set is never a uniformly convex domain. -/
theorem not_isUniformlyConvexDomainOfClass_empty {n : ℕ} (k : WithTop ℕ∞) :
    ¬ IsUniformlyConvexDomainOfClass k (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- The whole space `ℝⁿ` is never a uniformly convex bounded domain. -/
theorem not_isUniformlyConvexDomainOfClass_univ {n : ℕ} (k : WithTop ℕ∞) :
    ¬ IsUniformlyConvexDomainOfClass k (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  obtain ⟨C, hC⟩ := h.isBounded.subset_closedBall 0
  let x : EuclideanSpace ℝ (Fin n) := (max C 0 + 1) • EuclideanSpace.single ⟨0, h.dim_pos⟩ (1 : ℝ)
  have hx : ‖x‖ ≤ C := by simpa [mem_closedBall, dist_zero_right] using hC (mem_univ x)
  have hnx : ‖x‖ = max C 0 + 1 := by
    simp only [x, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max C 0 + 1)]
  linarith [le_max_left C 0]

/-- The bounded nonempty open annulus `ball 0 2 \ closedBall 0 1` in `ℝⁿ` is not a uniformly
convex domain (it fails convexity). -/
theorem not_isUniformlyConvexDomainOfClass_annulus {n : ℕ} (k : WithTop ℕ∞) :
    ¬ IsUniformlyConvexDomainOfClass k
      (ball (0 : EuclideanSpace ℝ (Fin n)) 2 \ closedBall 0 1) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, h.dim_pos⟩ 1
  have hmem : ∀ s : ℝ, |s| = 3 / 2 →
      s • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 \ closedBall 0 1 := fun s hs ↦ by
    simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, norm_smul,
      show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one, Real.norm_eq_abs, hs, not_le]
    norm_num
  have hmid := h.convex (hmem (3 / 2) (by norm_num)) (hmem (-(3 / 2)) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • ((3 / 2 : ℝ) • e₀) + (1 / 2 : ℝ) • ((-(3 / 2 : ℝ)) • e₀) = 0 by
    simp only [smul_smul]; norm_num] at hmid
  exact hmid.2 (mem_closedBall_self zero_le_one)

end UniformlyConvexDomains

/-! ### Section 2: Euclidean Monge–Ampère Hessian, determinant, and cofactor matrix -/

section MongeAmpereOperators

/-- The `n × n` Euclidean Hessian matrix of `u : ℝⁿ → ℝ` at `x`:
`(mongeAmpereHessian u x) i j = D²u(x)(eᵢ, eⱼ)`. -/
@[expose] def mongeAmpereHessian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Function-level unfolding equality for `PaperLib.PDE.mongeAmpereHessian`. -/
theorem mongeAmpereHessian_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereHessian u x = fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  ext i j; rw [mongeAmpereHessian]

/-- Entrywise evaluation of `PaperLib.PDE.mongeAmpereHessian`. -/
@[grind =]
theorem mongeAmpereHessian_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    mongeAmpereHessian u x i j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [mongeAmpereHessian]

/-- The Monge–Ampère Hessian determinant `det D²u(x) = (fderiv ℝ (∇ u) x).det`. -/
@[expose] def mongeAmpereDet {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (fderiv ℝ (∇ u) x).det

/-- Function-level unfolding equality for `PaperLib.PDE.mongeAmpereDet`. -/
theorem mongeAmpereDet_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    mongeAmpereDet u = fun x ↦ (fderiv ℝ (∇ u) x).det := by ext x; rw [mongeAmpereDet]

/-- Pointwise evaluation of `PaperLib.PDE.mongeAmpereDet`. -/
@[grind =]
theorem mongeAmpereDet_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : mongeAmpereDet u x = (fderiv ℝ (∇ u) x).det := by
  rw [mongeAmpereDet]

/-- The Monge–Ampère cofactor matrix `adjugate (D²u(x))` defining the linearized operator. -/
@[expose] def mongeAmpereCofactor {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ := (mongeAmpereHessian u x).adjugate

/-- Function-level unfolding equality for `PaperLib.PDE.mongeAmpereCofactor`. -/
theorem mongeAmpereCofactor_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereCofactor u x = (mongeAmpereHessian u x).adjugate := by rw [mongeAmpereCofactor]

/-- Entrywise evaluation of `PaperLib.PDE.mongeAmpereCofactor`. -/
@[grind =]
theorem mongeAmpereCofactor_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    mongeAmpereCofactor u x i j = (mongeAmpereHessian u x).adjugate i j := by
  rw [mongeAmpereCofactor]

/-- Symmetry of the Euclidean Hessian matrix at every `C²` point. -/
theorem mongeAmpereHessian_isSymm {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    (mongeAmpereHessian u x).IsSymm := by
  ext i j
  exact hu.isSymmSndFDerivAt (by norm_num) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Symmetry of the Monge–Ampère cofactor matrix at every `C²` point. -/
theorem mongeAmpereCofactor_isSymm {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    (mongeAmpereCofactor u x).IsSymm := by
  rw [mongeAmpereCofactor_def, Matrix.IsSymm, Matrix.adjugate_transpose,
    (mongeAmpereHessian_isSymm hu).eq]

/-- The determinant of `mongeAmpereHessian u x` equals `mongeAmpereDet u x` unconditionally. -/
@[simp]
theorem det_mongeAmpereHessian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (mongeAmpereHessian u x).det = mongeAmpereDet u x := by
  rw [mongeAmpereDet_apply, TauCeti.fderiv_gradient,
    (EuclideanSpace.basisFun (Fin n) ℝ).det_hessianOperator u x, ← Matrix.det_transpose]
  congr 1; ext i j; simp [mongeAmpereHessian_apply, EuclideanSpace.basisFun_apply]

/-- The determinant of `mongeAmpereCofactor u x` equals `(mongeAmpereDet u x) ^ (n - 1)`. -/
@[simp]
theorem det_mongeAmpereCofactor {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (mongeAmpereCofactor u x).det = (mongeAmpereDet u x) ^ (n - 1) := by
  rw [mongeAmpereCofactor_def, Matrix.det_adjugate, Fintype.card_fin, det_mongeAmpereHessian]

/-- Matrix identity `(D²u) * (cof D²u) = (det D²u) • I`. -/
theorem mongeAmpereHessian_mul_cofactor {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereHessian u x * mongeAmpereCofactor u x = mongeAmpereDet u x • 1 := by
  rw [mongeAmpereCofactor_def, Matrix.mul_adjugate, det_mongeAmpereHessian]

/-- Matrix identity `(cof D²u) * (D²u) = (det D²u) • I`. -/
theorem mongeAmpereCofactor_mul_hessian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereCofactor u x * mongeAmpereHessian u x = mongeAmpereDet u x • 1 := by
  rw [mongeAmpereCofactor_def, Matrix.adjugate_mul, det_mongeAmpereHessian]

/-- Positive definiteness of `mongeAmpereHessian u x` implies positive definiteness of
`mongeAmpereCofactor u x`. -/
theorem mongeAmpereCofactor_posDef {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : (mongeAmpereHessian u x).PosDef) :
    (mongeAmpereCofactor u x).PosDef := by
  have hdet_pos : 0 < (mongeAmpereHessian u x).det := hH.det_pos
  rw [show mongeAmpereCofactor u x = (mongeAmpereHessian u x).det • (mongeAmpereHessian u x)⁻¹ by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hdet_pos.ne'),
      one_smul, mongeAmpereCofactor_def]]
  exact hH.inv.smul hdet_pos

/-- Bilinear expansion of `mongeAmpereHessian u x` in Euclidean inner-product coordinates. -/
theorem dotProduct_mongeAmpereHessian_mulVec {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x η ξ : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp η ⬝ᵥ (mongeAmpereHessian u x *ᵥ WithLp.ofLp ξ) = fderiv ℝ (fderiv ℝ u) x η ξ := by
  have hexp : ∀ v : EuclideanSpace ℝ (Fin n), v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 :=
    fun v ↦ by ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hexp η, hexp ξ]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, mongeAmpereHessian_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Euclidean Hessian matrix of a convex `C²` function on an open set `Ω` is positive
semidefinite at every point of `Ω`. -/
theorem mongeAmpereHessian_posSemidef_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : (mongeAmpereHessian u x).PosSemidef := by
  have hx_at : ContDiffAt ℝ 2 u x := hu_cd.contDiffAt (hΩ.mem_nhds hx)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (mongeAmpereHessian_isSymm hx_at).eq, fun v ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hq : 0 ≤ ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ :=
    (hu_conv.isPositive_of_hasFDerivAt_gradient (hΩ.mem_nhds hx)
      (eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
        (hu_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero)
      ((hx_at.eventually_differentiableAt_gradient le_rfl).self_of_nhds).hasFDerivAt)
        |>.inner_nonneg_left w
  rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left] at hq
  simpa [w, star_trivial, ← dotProduct_mongeAmpereHessian_mulVec u x w w] using hq

/-- Explicit Hessian matrix evaluation on `TauCeti.mongeAmpereParaboloid`. -/
@[simp]
theorem mongeAmpereHessian_mongeAmpereParaboloid {n : ℕ} (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereHessian (mongeAmpereParaboloid α x₀ ℓ c) x = α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [mongeAmpereHessian_apply, ← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient,
    fderiv_gradient_mongeAmpereParaboloid]
  simp [Matrix.one_apply, EuclideanSpace.inner_single_right, eq_comm]

/-- Explicit Monge–Ampère determinant evaluation on `TauCeti.mongeAmpereParaboloid`. -/
@[simp]
theorem mongeAmpereDet_mongeAmpereParaboloid {n : ℕ} (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : mongeAmpereDet (mongeAmpereParaboloid α x₀ ℓ c) x = α ^ n := by
  rw [mongeAmpereDet_apply, det_fderiv_gradient_mongeAmpereParaboloid, finrank_euclideanSpace,
    Fintype.card_fin]

/-- Explicit cofactor matrix evaluation on `TauCeti.mongeAmpereParaboloid`. -/
@[simp]
theorem mongeAmpereCofactor_mongeAmpereParaboloid {n : ℕ} (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereCofactor (mongeAmpereParaboloid α x₀ ℓ c) x =
      α ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [mongeAmpereCofactor_def, mongeAmpereHessian_mongeAmpereParaboloid, Matrix.adjugate_smul,
    Matrix.adjugate_one, Fintype.card_fin]

/-- Explicit Hessian matrix evaluation on `TauCeti.mongeAmpereBowl`. -/
@[simp]
theorem mongeAmpereHessian_mongeAmpereBowl {n : ℕ} (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereHessian (mongeAmpereBowl α x₀ R) x = α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [mongeAmpereBowl_eq_mongeAmpereParaboloid, mongeAmpereHessian_mongeAmpereParaboloid]

/-- Explicit Monge–Ampère determinant evaluation on `TauCeti.mongeAmpereBowl`. -/
@[simp]
theorem mongeAmpereDet_mongeAmpereBowl {n : ℕ} (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereDet (mongeAmpereBowl α x₀ R) x = α ^ n := by
  rw [mongeAmpereBowl_eq_mongeAmpereParaboloid, mongeAmpereDet_mongeAmpereParaboloid]

/-- Explicit cofactor matrix evaluation on `TauCeti.mongeAmpereBowl`. -/
@[simp]
theorem mongeAmpereCofactor_mongeAmpereBowl {n : ℕ} (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereCofactor (mongeAmpereBowl α x₀ R) x =
      α ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [mongeAmpereBowl_eq_mongeAmpereParaboloid, mongeAmpereCofactor_mongeAmpereParaboloid]

/-- Quadratic lower and bilinear upper bounds for a matrix diagonalized in an orthonormal basis. -/
private lemma spectral_bilinear_bounds {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    {c C : ℝ} (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ)
    (hc : 0 < c) (hμ : ∀ i, c ≤ μ i ∧ μ i ≤ C) (hBeig : ∀ i, B.toEuclideanLin (b i) = μ i • b i) :
    (∀ ξ : EuclideanSpace ℝ (Fin n), c * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) ∧
    (∀ η ξ : EuclideanSpace ℝ (Fin n),
      |WithLp.ofLp η ⬝ᵥ (B *ᵥ WithLp.ofLp ξ)| ≤ C * ‖η‖ * ‖ξ‖) := by
  have hrepr : ∀ η ξ : EuclideanSpace ℝ (Fin n),
      WithLp.ofLp η ⬝ᵥ (B *ᵥ WithLp.ofLp ξ) = ∑ i : Fin n, μ i * ⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ :=
    fun η ξ ↦ by
      have h1 : WithLp.ofLp η ⬝ᵥ (B *ᵥ WithLp.ofLp ξ) = ⟪η, B.toEuclideanLin ξ⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, dotProduct_comm]
      conv_lhs => rw [h1, ← b.sum_repr' η, ← b.sum_repr' ξ, map_sum]
      simp_rw [map_smul, hBeig, smul_smul]; rw [b.orthonormal.inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [starRingEnd_apply, star_trivial]; ring
  have hparseval : ∀ v : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, (⟪b i, v⟫_ℝ) ^ 2 = ‖v‖ ^ 2 :=
    fun v ↦ by simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right v
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, hrepr ξ ξ, ← hparseval ξ, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg ⟪b i, ξ⟫_ℝ, (hμ i).1]
  · rw [hrepr η ξ]
    have hC0 : 0 ≤ C := hc.le.trans ((hμ ⟨0, hn⟩).1.trans (hμ ⟨0, hn⟩).2)
    calc |∑ i : Fin n, μ i * ⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ|
        ≤ ∑ i : Fin n, |μ i * ⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, C * (|⟪b i, η⟫_ℝ| * |⟪b i, ξ⟫_ℝ|) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hc.le.trans (hμ i).1), mul_assoc]
          exact mul_le_mul_of_nonneg_right (hμ i).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = C * ∑ i : Fin n, |⟪b i, η⟫_ℝ| * |⟪b i, ξ⟫_ℝ| := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (Real.sqrt (∑ i : Fin n, |⟪b i, η⟫_ℝ| ^ 2) *
          Real.sqrt (∑ i : Fin n, |⟪b i, ξ⟫_ℝ| ^ 2)) := mul_le_mul_of_nonneg_left (by
            simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
              (fun i ↦ |⟪b i, η⟫_ℝ|) (fun i ↦ |⟪b i, ξ⟫_ℝ|)) hC0
      _ = C * ‖η‖ * ‖ξ‖ := by simp only [sq_abs, hparseval, Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- Spectral uniform ellipticity lemma: if `u` has positive-semidefinite Hessian on `Ω`,
`lam ≤ mongeAmpereDet u x`, and `‖iteratedFDeriv ℝ 2 u x‖ ≤ M` with `0 < lam`, `0 < M`, and
`lam ≤ M ^ n`, then both `mongeAmpereHessian u` and `mongeAmpereCofactor u` are uniformly elliptic
on `Ω` with explicit sharp constants `lam / M ^ (n - 1)`, `M` and `lam / M`, `M ^ (n - 1)`. -/
theorem uniformlyEllipticOn_hessian_and_cofactor_of_bounds {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (hM : 0 < M) (hlamM : lam ≤ M ^ n)
    (hpsd : ∀ x ∈ Ω, (mongeAmpereHessian u x).PosSemidef)
    (hdet : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x)
    (hhess : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M) :
    UniformlyEllipticOn Ω (mongeAmpereHessian u) (lam / M ^ (n - 1)) M ∧
      UniformlyEllipticOn Ω (mongeAmpereCofactor u) (lam / M) (M ^ (n - 1)) := by
  have hMpow_pos : 0 < M ^ (n - 1) := pow_pos hM (n - 1)
  have hMn_eq : M * M ^ (n - 1) = M ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hpoint : ∀ x (hx : x ∈ Ω),
      let hA := (hpsd x hx).isHermitian
      (∀ i : Fin n, lam / M ^ (n - 1) ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ M) ∧
      (∀ i : Fin n, lam / M ≤ ∏ j ∈ Finset.univ.erase i, hA.eigenvalues j ∧
        ∏ j ∈ Finset.univ.erase i, hA.eigenvalues j ≤ M ^ (n - 1)) := fun x hx ↦ by
    set A := mongeAmpereHessian u x
    set hA := (hpsd x hx).isHermitian
    have heig_nn : ∀ j, 0 ≤ hA.eigenvalues j := (hpsd x hx).eigenvalues_nonneg
    have heig_le : ∀ j, hA.eigenvalues j ≤ M := fun j ↦ by
      let v : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis j
      have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
      have hquad : hA.eigenvalues j = iteratedFDeriv ℝ 2 u x ![v, v] := by
        have h1 : ⟪v, A.toEuclideanLin v⟫_ℝ = hA.eigenvalues j := by
          rw [hA.toEuclideanLin_eigenvectorBasis]
          change ⟪v, hA.eigenvalues j • v⟫_ℝ = hA.eigenvalues j
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
        rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, dotProduct_comm, dotProduct_mongeAmpereHessian_mulVec,
          iteratedFDeriv_two_apply]
        rfl
      rw [hquad]
      calc iteratedFDeriv ℝ 2 u x ![v, v]
          ≤ ‖iteratedFDeriv ℝ 2 u x ![v, v]‖ := le_abs_self _
        _ ≤ ‖iteratedFDeriv ℝ 2 u x‖ * ∏ k : Fin 2, ‖(![v, v] : Fin 2 → _) k‖ :=
            (iteratedFDeriv ℝ 2 u x).le_opNorm ![v, v]
        _ = ‖iteratedFDeriv ℝ 2 u x‖ := by simp [Fin.prod_univ_two, hv]
        _ ≤ M := hhess x hx
    have hprod_le : ∀ i, ∏ j ∈ Finset.univ.erase i, hA.eigenvalues j ≤ M ^ (n - 1) := fun i ↦
      (Finset.prod_le_prod₀ (fun j _ ↦ heig_nn j) (fun j _ ↦ heig_le j)).trans_eq
        (by simp [Finset.card_erase_of_mem])
    have hdet_prod : ∀ i, lam ≤ hA.eigenvalues i * ∏ j ∈ Finset.univ.erase i, hA.eigenvalues j :=
      fun i ↦ by
        have hd := hdet x hx; rw [← det_mongeAmpereHessian, hA.det_eq_prod_eigenvalues] at hd
        simpa [Finset.mul_prod_erase Finset.univ hA.eigenvalues (Finset.mem_univ i)] using hd
    refine ⟨fun i ↦ ⟨(div_le_iff₀ hMpow_pos).mpr
        ((hdet_prod i).trans (mul_le_mul_of_nonneg_left (hprod_le i) (heig_nn i))), heig_le i⟩,
      fun i ↦ ⟨(div_le_iff₀ hM).mpr ((hdet_prod i).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (heig_le i)
          (Finset.prod_nonneg fun j _ ↦ heig_nn j))), hprod_le i⟩⟩
  rw [uniformlyEllipticOn_iff, uniformlyEllipticOn_iff]
  refine ⟨⟨div_pos hlam hMpow_pos, (div_le_iff₀ hMpow_pos).mpr (by linarith), fun x hx ↦
      spectral_bilinear_bounds hn (hpsd x hx).isHermitian.eigenvectorBasis _
        (div_pos hlam hMpow_pos) (hpoint x hx).1 (fun i ↦ by simp)⟩,
    ⟨div_pos hlam hM, (div_le_iff₀ hM).mpr (by linarith), fun x hx ↦ ?_⟩⟩
  set A := mongeAmpereHessian u x; set hA := (hpsd x hx).isHermitian
  refine spectral_bilinear_bounds hn hA.eigenvectorBasis _ (div_pos hlam hM) (hpoint x hx).2
    (fun i ↦ ?_)
  have hAeig : A *ᵥ WithLp.ofLp (hA.eigenvectorBasis i) =
      hA.eigenvalues i • WithLp.ofLp (hA.eigenvectorBasis i) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp (hA.toEuclideanLin_eigenvectorBasis i)
  have hmul : A *ᵥ ((mongeAmpereCofactor u x) *ᵥ WithLp.ofLp (hA.eigenvectorBasis i)) =
      A *ᵥ ((∏ j ∈ Finset.univ.erase i, hA.eigenvalues j) •
        WithLp.ofLp (hA.eigenvectorBasis i)) := by
    rw [Matrix.mulVec_mulVec, mongeAmpereHessian_mul_cofactor, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul, hAeig, smul_smul, ← det_mongeAmpereHessian,
      hA.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [mul_comm, Finset.mul_prod_erase Finset.univ hA.eigenvalues (Finset.mem_univ i)]
  have hdet_ne : A.det ≠ 0 := by
    have hd := hdet x hx; rw [← det_mongeAmpereHessian] at hd; linarith
  have heq := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet_ne)) hmul
  exact WithLp.ofLp_injective 2
    (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using heq)

end MongeAmpereOperators

end PaperLib.PDE
