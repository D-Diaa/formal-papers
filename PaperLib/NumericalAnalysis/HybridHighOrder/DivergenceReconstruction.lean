module

public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Prod
import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities

/-!
# Divergence-Preserving Velocity Reconstruction for Hybrid High-Order Methods

Local double saddle-point well-posedness, Galerkin orthogonality, divergence-preserving
Raviart--Thomas velocity reconstruction, polynomial reproduction, local and global stability,
optimal approximation, and polynomial consistency for Hybrid High-Order (HHO) discretizations:

* **Double saddle-point systems
  (`PaperLib.NumericalAnalysis.HybridHighOrder.IsDoubleSaddleSolution`)**:
  variational formulation on real inner product spaces `(V₀, Q₁, Q₂)`, unconditional primal
  uniqueness, full multiplier uniqueness under joint constraint surjectivity, finite-dimensional
  existence and uniqueness via orthonormal coordinates and block double saddle-point nonsingularity,
  and Galerkin orthogonality with best-approximation energy bounds.
* **Divergence-preserving velocity reconstruction
  (`PaperLib.NumericalAnalysis.HybridHighOrder.IsDivPreservingRecon`)**:
  boundary normal-trace matching, divergence matching, Koszul-complement matching, and
  bubble-kernel orthogonality; uniqueness and existence from double saddle-point solvers;
  polynomial reproduction; local `L^2` stability; optimal `h^{k+1}` approximation; and
  polynomial consistency via Koszul and gradient direct-sum recovery.
* **Global `L^r` stability aggregation
  (`PaperLib.NumericalAnalysis.HybridHighOrder.globalLrNorm`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.global_lr_norm_le_of_local_bounds`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.global_lr_norm_le_of_local_bounds_dim`)**:
  cellwise-to-global `L^r` aggregation for general `r ≥ 1` combining arbitrary inverse scaling
  (in particular `h_T^{1 + d(1/r - 1/2)}` in dimension `d`), `ℓ^2`-to-`ℓ^r` embedding,
  Hölder's inequality, and discrete Sobolev bounds.

## Main declarations

* Double saddle-point well-posedness:
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDoubleSaddleSolution`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.isDoubleSaddleSolution_def`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.isDoubleSaddleSolution_iff`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDoubleSaddleSolution.fst_eq`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDoubleSaddleSolution.unique`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.surjective_prod_iff`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.existsUnique_doubleSaddleSolution`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDoubleSaddleSolution.inner_sub_eq`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDoubleSaddleSolution.norm_sub_le`.
* Divergence-preserving reconstruction:
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDivPreservingRecon`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.isDivPreservingRecon_def`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.isDivPreservingRecon_iff`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDivPreservingRecon.unique`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.isDivPreservingRecon_of_doubleSaddle`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDivPreservingRecon.reproduces_poly`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDivPreservingRecon.norm_sub_le`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDivPreservingRecon.interp_error_le`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.IsDivPreservingRecon.proj_eq_of_isCompl`.
* Global `L^r` aggregation:
  `PaperLib.NumericalAnalysis.HybridHighOrder.globalLrNorm`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.globalLrNorm_def`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.globalLrNorm_apply`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.globalLrNorm_le_brokenNorm_of_two_le`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.globalLrNorm_le_mul_brokenNorm_of_le_two`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.global_lr_norm_le_of_local_bounds`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.global_lr_norm_le_of_local_bounds_dim`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

open HybridHighOrder

namespace PaperLib.NumericalAnalysis.HybridHighOrder

/-! ### 1. Double Saddle-Point Well-Posedness and Galerkin Orthogonality -/

section DoubleSaddle

variable {V₀ Q₁ Q₂ : Type*}
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [NormedAddCommGroup Q₁] [InnerProductSpace ℝ Q₁]
  [NormedAddCommGroup Q₂] [InnerProductSpace ℝ Q₂]

/-- Variational double saddle-point solution predicate for `(v₀, ψ₁, ψ₂) ∈ V₀ × Q₁ × Q₂`
subject to `B₁ v₀ = g₁`, `B₂ v₀ = g₂`, and
`⟪v₀, w⟫_ℝ + ⟪B₁ w, ψ₁⟫_ℝ + ⟪B₂ w, ψ₂⟫_ℝ = ⟪f, w⟫_ℝ` for all `w : V₀`. -/
@[expose] def IsDoubleSaddleSolution (B₁ : V₀ →ₗ[ℝ] Q₁) (B₂ : V₀ →ₗ[ℝ] Q₂)
    (f : V₀) (g₁ : Q₁) (g₂ : Q₂) (sol : V₀ × Q₁ × Q₂) : Prop :=
  B₁ sol.1 = g₁ ∧
    B₂ sol.1 = g₂ ∧
    ∀ w : V₀, ⟪sol.1, w⟫_ℝ + ⟪B₁ w, sol.2.1⟫_ℝ + ⟪B₂ w, sol.2.2⟫_ℝ = ⟪f, w⟫_ℝ

/-- Definitional unfolding of `IsDoubleSaddleSolution`. -/
theorem isDoubleSaddleSolution_def (B₁ : V₀ →ₗ[ℝ] Q₁) (B₂ : V₀ →ₗ[ℝ] Q₂)
    (f : V₀) (g₁ : Q₁) (g₂ : Q₂) (sol : V₀ × Q₁ × Q₂) :
    IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol =
      (B₁ sol.1 = g₁ ∧
        B₂ sol.1 = g₂ ∧
        ∀ w : V₀,
          ⟪sol.1, w⟫_ℝ + ⟪B₁ w, sol.2.1⟫_ℝ + ⟪B₂ w, sol.2.2⟫_ℝ = ⟪f, w⟫_ℝ) :=
  rfl

@[grind =]
theorem isDoubleSaddleSolution_iff {B₁ : V₀ →ₗ[ℝ] Q₁} {B₂ : V₀ →ₗ[ℝ] Q₂}
    {f : V₀} {g₁ : Q₁} {g₂ : Q₂} {sol : V₀ × Q₁ × Q₂} :
    IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol ↔
      B₁ sol.1 = g₁ ∧
        B₂ sol.1 = g₂ ∧
        ∀ w : V₀,
          ⟪sol.1, w⟫_ℝ + ⟪B₁ w, sol.2.1⟫_ℝ + ⟪B₂ w, sol.2.2⟫_ℝ = ⟪f, w⟫_ℝ :=
  Iff.rfl

namespace IsDoubleSaddleSolution

variable {B₁ : V₀ →ₗ[ℝ] Q₁} {B₂ : V₀ →ₗ[ℝ] Q₂}
  {f : V₀} {g₁ : Q₁} {g₂ : Q₂} {sol : V₀ × Q₁ × Q₂}

/-- First linear constraint satisfied by a double saddle-point solution. -/
theorem constraint₁_eq (h : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol) :
    B₁ sol.1 = g₁ := h.1

/-- Second linear constraint satisfied by a double saddle-point solution. -/
theorem constraint₂_eq (h : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol) :
    B₂ sol.1 = g₂ := h.2.1

/-- Variational equilibrium equation satisfied by a double saddle-point solution. -/
theorem variational (h : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol) (w : V₀) :
    ⟪sol.1, w⟫_ℝ + ⟪B₁ w, sol.2.1⟫_ℝ + ⟪B₂ w, sol.2.2⟫_ℝ = ⟪f, w⟫_ℝ :=
  h.2.2 w

/-- Unconditional primal uniqueness: any two double saddle-point solutions share the same
primal component `sol₁.1 = sol₂.1`. -/
theorem fst_eq {sol₁ sol₂ : V₀ × Q₁ × Q₂}
    (h₁ : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol₁)
    (h₂ : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol₂) :
    sol₁.1 = sol₂.1 := by
  let e : V₀ := sol₁.1 - sol₂.1
  have hc₁ : B₁ e = 0 := by simp [e, h₁.constraint₁_eq, h₂.constraint₁_eq]
  have hc₂ : B₂ e = 0 := by simp [e, h₁.constraint₂_eq, h₂.constraint₂_eq]
  have hv1 := h₁.variational e
  have hv2 := h₂.variational e
  rw [hc₁, hc₂, inner_zero_left, inner_zero_left, add_zero, add_zero] at hv1 hv2
  have hee : ⟪e, e⟫_ℝ = 0 := by rw [inner_sub_left, hv1, hv2, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hee)

/-- Uniqueness of the first Lagrange multiplier `ψ₁` when `B₁` is surjective onto `Q₁`
within `ker B₂`. -/
theorem snd_fst_eq {sol₁ sol₂ : V₀ × Q₁ × Q₂}
    (h₁ : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol₁)
    (h₂ : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol₂)
    (hB₁ : ∀ q : Q₁, ∃ w : V₀, B₁ w = q ∧ B₂ w = 0) :
    sol₁.2.1 = sol₂.2.1 := by
  obtain ⟨w, hw₁, hw₂⟩ := hB₁ (sol₁.2.1 - sol₂.2.1)
  have hfst : sol₁.1 = sol₂.1 := fst_eq h₁ h₂
  have hv1 := h₁.variational w
  have hv2 := h₂.variational w
  rw [hfst, hw₁, hw₂, inner_zero_left, add_zero] at hv1
  rw [hw₁, hw₂, inner_zero_left, add_zero] at hv2
  have hsub : ⟪sol₁.2.1 - sol₂.2.1, sol₁.2.1 - sol₂.2.1⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

/-- Uniqueness of the second Lagrange multiplier `ψ₂` when `B₂` is surjective onto `Q₂`
within `ker B₁`. -/
theorem snd_snd_eq {sol₁ sol₂ : V₀ × Q₁ × Q₂}
    (h₁ : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol₁)
    (h₂ : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol₂)
    (hB₂ : ∀ q : Q₂, ∃ w : V₀, B₁ w = 0 ∧ B₂ w = q) :
    sol₁.2.2 = sol₂.2.2 := by
  obtain ⟨w, hw₁, hw₂⟩ := hB₂ (sol₁.2.2 - sol₂.2.2)
  have hfst : sol₁.1 = sol₂.1 := fst_eq h₁ h₂
  have hv1 := h₁.variational w
  have hv2 := h₂.variational w
  rw [hfst, hw₁, hw₂, inner_zero_left, add_zero] at hv1
  rw [hw₁, hw₂, inner_zero_left, add_zero] at hv2
  have hsub : ⟪sol₁.2.2 - sol₂.2.2, sol₁.2.2 - sol₂.2.2⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

/-- Full uniqueness of `(v₀, ψ₁, ψ₂)` when the joint constraint map `B₁.prod B₂` is
surjective onto `Q₁ × Q₂`. -/
theorem unique {sol₁ sol₂ : V₀ × Q₁ × Q₂}
    (h₁ : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol₁)
    (h₂ : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol₂)
    (hsurj : Function.Surjective (B₁.prod B₂)) :
    sol₁ = sol₂ := by
  ext
  · exact fst_eq h₁ h₂
  · exact snd_fst_eq h₁ h₂ fun q₁ ↦ by obtain ⟨w, hw⟩ := hsurj (q₁, 0); exact ⟨w, Prod.mk.inj hw⟩
  · exact snd_snd_eq h₁ h₂ fun q₂ ↦ by obtain ⟨w, hw⟩ := hsurj (0, q₂); exact ⟨w, Prod.mk.inj hw⟩

/-- Galerkin orthogonality on the constrained affine manifold: for any `z_hat : V₀` matching
`g₁` and `g₂`, `⟪v₀, v₀ - z_hat⟫_ℝ = ⟪f, v₀ - z_hat⟫_ℝ`. -/
theorem inner_sub_eq (h : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol)
    {z_hat : V₀} (hz₁ : B₁ z_hat = g₁) (hz₂ : B₂ z_hat = g₂) :
    ⟪sol.1, sol.1 - z_hat⟫_ℝ = ⟪f, sol.1 - z_hat⟫_ℝ := by
  have hw₁ : B₁ (sol.1 - z_hat) = 0 := by simp [h.constraint₁_eq, hz₁]
  have hw₂ : B₂ (sol.1 - z_hat) = 0 := by simp [h.constraint₂_eq, hz₂]
  have hv := h.variational (sol.1 - z_hat)
  rwa [hw₁, hw₂, inner_zero_left, inner_zero_left, add_zero, add_zero] at hv

/-- Residual orthogonality `⟪f - v₀, v₀ - z_hat⟫_ℝ = 0` for any admissible `z_hat : V₀`. -/
theorem inner_sub_sub_eq_zero
    (h : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol)
    {z_hat : V₀} (hz₁ : B₁ z_hat = g₁) (hz₂ : B₂ z_hat = g₂) :
    ⟪f - sol.1, sol.1 - z_hat⟫_ℝ = 0 := by
  rw [inner_sub_left, h.inner_sub_eq hz₁ hz₂, sub_self]

/-- Pythagorean energy identity `‖f - z_hat‖ ^ 2 = ‖f - v₀‖ ^ 2 + ‖v₀ - z_hat‖ ^ 2`
for any admissible `z_hat : V₀`. -/
theorem norm_sub_sq_eq
    (h : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol)
    {z_hat : V₀} (hz₁ : B₁ z_hat = g₁) (hz₂ : B₂ z_hat = g₂) :
    ‖f - z_hat‖ ^ 2 = ‖f - sol.1‖ ^ 2 + ‖sol.1 - z_hat‖ ^ 2 := by
  have hsplit : f - z_hat = (f - sol.1) + (sol.1 - z_hat) := by abel
  rw [hsplit, norm_add_sq_real, h.inner_sub_sub_eq_zero hz₁ hz₂]; ring

/-- Energy bound `‖v₀ - z_hat‖ ≤ ‖f - z_hat‖` for any admissible `z_hat : V₀`. -/
theorem norm_sub_le
    (h : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol)
    {z_hat : V₀} (hz₁ : B₁ z_hat = g₁) (hz₂ : B₂ z_hat = g₂) :
    ‖sol.1 - z_hat‖ ≤ ‖f - z_hat‖ := by
  have hsq : ‖sol.1 - z_hat‖ ^ 2 ≤ ‖f - z_hat‖ ^ 2 := by
    rw [h.norm_sub_sq_eq hz₁ hz₂]; linarith [sq_nonneg ‖f - sol.1‖]
  nlinarith [norm_nonneg (sol.1 - z_hat), norm_nonneg (f - z_hat)]

/-- Best-approximation property: `v₀` minimizes distance to `f` over all `z_hat : V₀`
satisfying `B₁ z_hat = g₁` and `B₂ z_hat = g₂`. -/
theorem norm_rhs_sub_le
    (h : IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol)
    {z_hat : V₀} (hz₁ : B₁ z_hat = g₁) (hz₂ : B₂ z_hat = g₂) :
    ‖f - sol.1‖ ≤ ‖f - z_hat‖ := by
  have hsq : ‖f - sol.1‖ ^ 2 ≤ ‖f - z_hat‖ ^ 2 := by
    rw [h.norm_sub_sq_eq hz₁ hz₂]; linarith [sq_nonneg ‖sol.1 - z_hat‖]
  nlinarith [norm_nonneg (f - sol.1), norm_nonneg (f - z_hat)]

end IsDoubleSaddleSolution

/-- Surjectivity of the joint constraint map `B₁.prod B₂` is equivalent to surjectivity of
`B₁` together with surjectivity of `B₂` onto `Q₂` within `ker B₁`. -/
theorem surjective_prod_iff (B₁ : V₀ →ₗ[ℝ] Q₁) (B₂ : V₀ →ₗ[ℝ] Q₂) :
    Function.Surjective (B₁.prod B₂) ↔
      Function.Surjective B₁ ∧
        ∀ q₂ : Q₂, ∃ w : V₀, B₁ w = 0 ∧ B₂ w = q₂ := by
  refine ⟨fun h ↦ ⟨fun q₁ ↦ ?_, fun q₂ ↦ ?_⟩, fun ⟨hB₁, hker⟩ ⟨q₁, q₂⟩ ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h (q₁, 0); exact ⟨w, (Prod.mk.inj hw).1⟩
  · obtain ⟨w, hw⟩ := h (0, q₂); exact ⟨w, Prod.mk.inj hw⟩
  · obtain ⟨w₁, hw₁⟩ := hB₁ q₁
    obtain ⟨w₂, hw₂_1, hw₂_2⟩ := hker (q₂ - B₂ w₁)
    exact ⟨w₁ + w₂, by simp [LinearMap.prod_apply, hw₁, hw₂_1, hw₂_2]⟩

private lemma toMatrix_mulVec_repr {E F ιE ιF : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ιE] [DecidableEq ιE]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ιF]
    (bE : OrthonormalBasis ιE ℝ E) (bF : OrthonormalBasis ιF ℝ F)
    (T : E →ₗ[ℝ] F) (x : E) :
    LinearMap.toMatrix bE.toBasis bF.toBasis T *ᵥ (bE.repr x).ofLp = (bF.repr (T x)).ofLp := by
  classical exact LinearMap.toMatrix_mulVec_repr bE.toBasis bF.toBasis T x

private lemma dotProduct_transpose_mulVec_repr {E F ιE ιF : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ιE] [DecidableEq ιE]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ιF]
    (bE : OrthonormalBasis ιE ℝ E) (bF : OrthonormalBasis ιF ℝ F)
    (T : E →ₗ[ℝ] F) (w : E) (y : F) :
    (bE.repr w).ofLp ⬝ᵥ
        ((LinearMap.toMatrix bE.toBasis bF.toBasis T)ᵀ *ᵥ (bF.repr y).ofLp) =
      ⟪T w, y⟫_ℝ := by
  classical
  calc (bE.repr w).ofLp ⬝ᵥ
          ((LinearMap.toMatrix bE.toBasis bF.toBasis T)ᵀ *ᵥ (bF.repr y).ofLp)
      = ((bF.repr y).ofLp ᵥ* LinearMap.toMatrix bE.toBasis bF.toBasis T) ⬝ᵥ
          (bE.repr w).ofLp := by rw [Matrix.mulVec_transpose, dotProduct_comm]
    _ = (LinearMap.toMatrix bE.toBasis bF.toBasis T *ᵥ (bE.repr w).ofLp) ⬝ᵥ
          (bF.repr y).ofLp := by rw [← Matrix.dotProduct_mulVec, dotProduct_comm]
    _ = (bF.repr (T w)).ofLp ⬝ᵥ (bF.repr y).ofLp := by rw [toMatrix_mulVec_repr]
    _ = ⟪bF.repr (T w), bF.repr y⟫_ℝ := by
        rw [PiLp.inner_apply, dotProduct]; simp [RCLike.inner_apply, mul_comm]
    _ = ⟪T w, y⟫_ℝ := bF.repr.inner_map_map (T w) y

private lemma dotProduct_repr_eq_inner {E ιE : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ιE]
    (bE : OrthonormalBasis ιE ℝ E) (u w : E) :
    (bE.repr w).ofLp ⬝ᵥ (bE.repr u).ofLp = ⟪u, w⟫_ℝ := by
  calc (bE.repr w).ofLp ⬝ᵥ (bE.repr u).ofLp
      = ⟪bE.repr w, bE.repr u⟫_ℝ := by
        rw [PiLp.inner_apply, dotProduct]; simp [RCLike.inner_apply, mul_comm]
    _ = ⟪w, u⟫_ℝ := bE.repr.inner_map_map w u
    _ = ⟪u, w⟫_ℝ := real_inner_comm u w

/-- Existence and uniqueness of the double saddle-point solution in finite dimensions:
choosing orthonormal bases via `stdOrthonormalBasis ℝ` reduces the variational system to
`Matrix.existsUnique_doubleSaddleMatrix_mulVec_of_posDef`. -/
theorem existsUnique_doubleSaddleSolution
    [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ Q₁] [FiniteDimensional ℝ Q₂]
    (B₁ : V₀ →ₗ[ℝ] Q₁) (B₂ : V₀ →ₗ[ℝ] Q₂)
    (hsurj : Function.Surjective (B₁.prod B₂))
    (f : V₀) (g₁ : Q₁) (g₂ : Q₂) :
    ∃! sol : V₀ × Q₁ × Q₂,
      IsDoubleSaddleSolution B₁ B₂ f g₁ g₂ sol := by
  classical
  let bV := stdOrthonormalBasis ℝ V₀
  let bQ₁ := stdOrthonormalBasis ℝ Q₁
  let bQ₂ := stdOrthonormalBasis ℝ Q₂
  let M₁ := LinearMap.toMatrix bV.toBasis bQ₁.toBasis B₁
  let M₂ := LinearMap.toMatrix bV.toBasis bQ₂.toBasis B₂
  let M := Matrix.fromRows M₁ M₂
  have hM : M.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    obtain ⟨w, hw⟩ := hsurj
      (bQ₁.repr.symm (WithLp.toLp 2 (y ∘ Sum.inl)), bQ₂.repr.symm (WithLp.toLp 2 (y ∘ Sum.inr)))
    obtain ⟨hw₁, hw₂⟩ := Prod.mk.inj hw
    refine ⟨(bV.repr w).ofLp, ?_⟩
    ext i
    rcases i with iq₁ | iq₂
    · change (M₁ *ᵥ (bV.repr w).ofLp) iq₁ = y (Sum.inl iq₁)
      rw [toMatrix_mulVec_repr, hw₁, bQ₁.repr.apply_symm_apply]; rfl
    · change (M₂ *ᵥ (bV.repr w).ofLp) iq₂ = y (Sum.inr iq₂)
      rw [toMatrix_mulVec_repr, hw₂, bQ₂.repr.apply_symm_apply]; rfl
  have hC0 : (0 :
      Matrix Empty (Fin (Module.finrank ℝ Q₁) ⊕ Fin (Module.finrank ℝ Q₂)) ℝ).HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    exact fun y ↦ ⟨0, by ext i; exact i.elim⟩
  let rhsVec := Sum.elim
    (Sum.elim (bV.repr f).ofLp
      (Sum.elim (-(bQ₁.repr g₁).ofLp) (-(bQ₂.repr g₂).ofLp)))
    Empty.elim
  obtain ⟨u, hu, _⟩ := Matrix.existsUnique_doubleSaddleMatrix_mulVec_of_posDef
    (Matrix.PosDef.one (n := Fin (Module.finrank ℝ V₀))) hM hC0 rhsVec
  let x := u ∘ Sum.inl ∘ Sum.inl
  let y₁ := u ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl
  let y₂ := u ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr
  let v₀ : V₀ := bV.repr.symm (WithLp.toLp 2 x)
  let ψ₁ : Q₁ := bQ₁.repr.symm (WithLp.toLp 2 y₁)
  let ψ₂ : Q₂ := bQ₂.repr.symm (WithLp.toLp 2 y₂)
  have hu_eq : u = Matrix.vec3 x (Sum.elim y₁ y₂) Empty.elim := by
    rw [Matrix.vec3_def]
    ext i; rcases i with (iv | (iq₁ | iq₂)) | ie <;> [rfl; rfl; rfl; exact ie.elim]
  rw [hu_eq, Matrix.doubleSaddleMatrix_eq_fromBlocks3, Matrix.fromBlocks3_mulVec_vec3,
    Matrix.vec3_def] at hu
  have hrow1 : (1 : Matrix _ _ ℝ) *ᵥ x + Mᵀ *ᵥ Sum.elim y₁ y₂ +
      (0 : Matrix _ Empty ℝ) *ᵥ Empty.elim = (bV.repr f).ofLp := by
    funext iv; exact congrArg (fun f ↦ f (Sum.inl (Sum.inl iv))) hu
  have hrow2 : -M *ᵥ x + 0 *ᵥ Sum.elim y₁ y₂ + 0ᵀ *ᵥ Empty.elim =
      Sum.elim (-(bQ₁.repr g₁).ofLp) (-(bQ₂.repr g₂).ofLp) := by
    funext iqg; exact congrArg (fun f ↦ f (Sum.inl (Sum.inr iqg))) hu
  simp only [Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero] at hrow1 hrow2
  have hsol₁ : B₁ v₀ = g₁ := by
    apply bQ₁.repr.injective; ext iq₁
    have hq : -(M₁ *ᵥ (bV.repr v₀).ofLp) iq₁ = -(bQ₁.repr g₁).ofLp iq₁ := by
      simpa [M, v₀, x, bV.repr.apply_symm_apply] using congrArg (fun f ↦ f (Sum.inl iq₁)) hrow2
    rw [← toMatrix_mulVec_repr bV bQ₁ B₁ v₀]; exact neg_injective hq
  have hsol₂ : B₂ v₀ = g₂ := by
    apply bQ₂.repr.injective; ext iq₂
    have hg : -(M₂ *ᵥ (bV.repr v₀).ofLp) iq₂ = -(bQ₂.repr g₂).ofLp iq₂ := by
      simpa [M, v₀, x, bV.repr.apply_symm_apply] using congrArg (fun f ↦ f (Sum.inr iq₂)) hrow2
    rw [← toMatrix_mulVec_repr bV bQ₂ B₂ v₀]; exact neg_injective hg
  have hvar_sol : ∀ w : V₀,
      ⟪v₀, w⟫_ℝ + ⟪B₁ w, ψ₁⟫_ℝ + ⟪B₂ w, ψ₂⟫_ℝ = ⟪f, w⟫_ℝ := by
    intro w
    have hMT : Mᵀ *ᵥ Sum.elim y₁ y₂ = M₁ᵀ *ᵥ (bQ₁.repr ψ₁).ofLp + M₂ᵀ *ᵥ (bQ₂.repr ψ₂).ofLp := by
      have htrans : Mᵀ = Matrix.fromCols M₁ᵀ M₂ᵀ := by simp [M, Matrix.transpose_fromRows]
      rw [htrans, Matrix.fromCols_mulVec_sumElim]
      simp [ψ₁, ψ₂, bQ₁.repr.apply_symm_apply, bQ₂.repr.apply_symm_apply]
    have hdot := congrArg (fun r ↦ (bV.repr w).ofLp ⬝ᵥ r) hrow1
    rw [hMT] at hdot
    have hx : x = (bV.repr v₀).ofLp := by simp [v₀, bV.repr.apply_symm_apply]
    rwa [hx, dotProduct_add, dotProduct_add, dotProduct_repr_eq_inner,
      dotProduct_transpose_mulVec_repr, dotProduct_transpose_mulVec_repr,
      dotProduct_repr_eq_inner, ← add_assoc] at hdot
  exact ⟨(v₀, ψ₁, ψ₂), ⟨hsol₁, hsol₂, hvar_sol⟩,
    fun sol' hsol' ↦ hsol'.unique ⟨hsol₁, hsol₂, hvar_sol⟩ hsurj⟩

end DoubleSaddle

/-! ### 2. Divergence-Preserving Velocity Reconstruction -/

section VelocityReconstruction

variable {V_loc RT_loc Bdry_loc Q_loc G_c : Type*}
  [AddCommGroup V_loc] [Module ℝ V_loc]
  [NormedAddCommGroup RT_loc] [InnerProductSpace ℝ RT_loc]
  [AddCommGroup Bdry_loc] [Module ℝ Bdry_loc]
  [AddCommGroup Q_loc] [Module ℝ Q_loc]
  [AddCommGroup G_c] [Module ℝ G_c]

/-- Characterization of an HHO divergence-preserving velocity reconstruction operator
`R_T : V_loc →ₗ[ℝ] RT_loc` solving the local boundary-matching, divergence-matching,
Koszul-matching, and bubble-kernel variational saddle-point system. -/
@[expose] def IsDivPreservingRecon
    (normalTrace : RT_loc →ₗ[ℝ] Bdry_loc) (bdryTrace : V_loc →ₗ[ℝ] Bdry_loc)
    (divOp : RT_loc →ₗ[ℝ] Q_loc) (divRHS : V_loc →ₗ[ℝ] Q_loc)
    (koszulProj : RT_loc →ₗ[ℝ] G_c) (cellVal : V_loc →ₗ[ℝ] RT_loc)
    (R_T : V_loc →ₗ[ℝ] RT_loc) : Prop :=
  (∀ v_hat : V_loc, normalTrace (R_T v_hat) = bdryTrace v_hat) ∧
    (∀ v_hat : V_loc, divOp (R_T v_hat) = divRHS v_hat) ∧
    (∀ v_hat : V_loc, koszulProj (R_T v_hat) = koszulProj (cellVal v_hat)) ∧
    (∀ (v_hat : V_loc) (w : RT_loc),
      normalTrace w = 0 → divOp w = 0 → koszulProj w = 0 →
        ⟪R_T v_hat, w⟫_ℝ = ⟪cellVal v_hat, w⟫_ℝ)

/-- Definitional unfolding of `IsDivPreservingRecon`. -/
theorem isDivPreservingRecon_def
    (normalTrace : RT_loc →ₗ[ℝ] Bdry_loc) (bdryTrace : V_loc →ₗ[ℝ] Bdry_loc)
    (divOp : RT_loc →ₗ[ℝ] Q_loc) (divRHS : V_loc →ₗ[ℝ] Q_loc)
    (koszulProj : RT_loc →ₗ[ℝ] G_c) (cellVal : V_loc →ₗ[ℝ] RT_loc)
    (R_T : V_loc →ₗ[ℝ] RT_loc) :
    IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T =
      ((∀ v_hat : V_loc, normalTrace (R_T v_hat) = bdryTrace v_hat) ∧
        (∀ v_hat : V_loc, divOp (R_T v_hat) = divRHS v_hat) ∧
        (∀ v_hat : V_loc, koszulProj (R_T v_hat) = koszulProj (cellVal v_hat)) ∧
        (∀ (v_hat : V_loc) (w : RT_loc),
          normalTrace w = 0 → divOp w = 0 → koszulProj w = 0 →
            ⟪R_T v_hat, w⟫_ℝ = ⟪cellVal v_hat, w⟫_ℝ)) :=
  rfl

@[grind =]
theorem isDivPreservingRecon_iff
    {normalTrace : RT_loc →ₗ[ℝ] Bdry_loc} {bdryTrace : V_loc →ₗ[ℝ] Bdry_loc}
    {divOp : RT_loc →ₗ[ℝ] Q_loc} {divRHS : V_loc →ₗ[ℝ] Q_loc}
    {koszulProj : RT_loc →ₗ[ℝ] G_c} {cellVal : V_loc →ₗ[ℝ] RT_loc}
    {R_T : V_loc →ₗ[ℝ] RT_loc} :
    IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T ↔
      (∀ v_hat : V_loc, normalTrace (R_T v_hat) = bdryTrace v_hat) ∧
        (∀ v_hat : V_loc, divOp (R_T v_hat) = divRHS v_hat) ∧
        (∀ v_hat : V_loc, koszulProj (R_T v_hat) = koszulProj (cellVal v_hat)) ∧
        (∀ (v_hat : V_loc) (w : RT_loc),
          normalTrace w = 0 → divOp w = 0 → koszulProj w = 0 →
            ⟪R_T v_hat, w⟫_ℝ = ⟪cellVal v_hat, w⟫_ℝ) :=
  Iff.rfl

namespace IsDivPreservingRecon

variable {normalTrace : RT_loc →ₗ[ℝ] Bdry_loc} {bdryTrace : V_loc →ₗ[ℝ] Bdry_loc}
  {divOp : RT_loc →ₗ[ℝ] Q_loc} {divRHS : V_loc →ₗ[ℝ] Q_loc}
  {koszulProj : RT_loc →ₗ[ℝ] G_c} {cellVal : V_loc →ₗ[ℝ] RT_loc}
  {R_T : V_loc →ₗ[ℝ] RT_loc}

/-- Boundary normal trace matching `normalTrace (R_T v_hat) = bdryTrace v_hat`. -/
theorem normalTrace_apply
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (v_hat : V_loc) : normalTrace (R_T v_hat) = bdryTrace v_hat := h.1 v_hat

/-- Divergence matching `divOp (R_T v_hat) = divRHS v_hat`. -/
theorem divOp_apply
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (v_hat : V_loc) : divOp (R_T v_hat) = divRHS v_hat := h.2.1 v_hat

/-- Koszul-complement matching `koszulProj (R_T v_hat) = koszulProj (cellVal v_hat)`. -/
theorem koszulProj_apply
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (v_hat : V_loc) : koszulProj (R_T v_hat) = koszulProj (cellVal v_hat) := h.2.2.1 v_hat

/-- Bubble-kernel variational orthogonality `⟪R_T v_hat, w⟫_ℝ = ⟪cellVal v_hat, w⟫_ℝ`. -/
theorem inner_eq
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (v_hat : V_loc) {w : RT_loc}
    (hnt : normalTrace w = 0) (hdiv : divOp w = 0) (hkos : koszulProj w = 0) :
    ⟪R_T v_hat, w⟫_ℝ = ⟪cellVal v_hat, w⟫_ℝ :=
  h.2.2.2 v_hat w hnt hdiv hkos

/-- Uniqueness of the divergence-preserving velocity reconstruction operator `R_T`. -/
theorem unique {R₁ R₂ : V_loc →ₗ[ℝ] RT_loc}
    (h₁ : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R₁)
    (h₂ : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R₂) :
    R₁ = R₂ := by
  ext v_hat
  let e : RT_loc := R₁ v_hat - R₂ v_hat
  have hnt : normalTrace e = 0 := by simp [e, h₁.normalTrace_apply, h₂.normalTrace_apply]
  have hdiv : divOp e = 0 := by simp [e, h₁.divOp_apply, h₂.divOp_apply]
  have hkos : koszulProj e = 0 := by simp [e, h₁.koszulProj_apply, h₂.koszulProj_apply]
  have hee : ⟪e, e⟫_ℝ = 0 := by
    rw [inner_sub_left, h₁.inner_eq v_hat hnt hdiv hkos, h₂.inner_eq v_hat hnt hdiv hkos, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hee)

/-- Polynomial reproduction: if `v_T : RT_loc` has cell component `cellVal (I_T v_T) = v_T`,
zero normal boundary jump `normalTrace v_T = bdryTrace (I_T v_T)`, and consistent divergence
`divOp v_T = divRHS (I_T v_T)`, then `R_T (I_T v_T) = v_T`. -/
theorem reproduces_poly
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (I_T : RT_loc →ₗ[ℝ] V_loc) {v_T : RT_loc}
    (hcell : cellVal (I_T v_T) = v_T)
    (hbdry : normalTrace v_T = bdryTrace (I_T v_T))
    (hdiv : divOp v_T = divRHS (I_T v_T)) :
    R_T (I_T v_T) = v_T := by
  let w : RT_loc := R_T (I_T v_T) - v_T
  have hnt_w : normalTrace w = 0 := by simp [w, h.normalTrace_apply, hbdry]
  have hdiv_w : divOp w = 0 := by simp [w, h.divOp_apply, hdiv]
  have hkos_w : koszulProj w = 0 := by simp [w, h.koszulProj_apply, hcell]
  have hvar := h.inner_eq (I_T v_T) hnt_w hdiv_w hkos_w
  rw [hcell] at hvar
  have hww : ⟪w, w⟫_ℝ = 0 := by rw [inner_sub_left, hvar, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)

/-- Linearity decomposition `cellVal v_hat - R_T v_hat = R_T (I_T (cellVal v_hat) - v_hat)`
obtained from polynomial reproduction on `v_T = cellVal v_hat`. -/
theorem sub_apply_eq_recon_sub
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (I_T : RT_loc →ₗ[ℝ] V_loc) (v_hat : V_loc)
    (hcell : cellVal (I_T (cellVal v_hat)) = cellVal v_hat)
    (hbdry : normalTrace (cellVal v_hat) = bdryTrace (I_T (cellVal v_hat)))
    (hdiv : divOp (cellVal v_hat) = divRHS (I_T (cellVal v_hat))) :
    cellVal v_hat - R_T v_hat = R_T (I_T (cellVal v_hat) - v_hat) := by
  rw [map_sub, h.reproduces_poly I_T hcell hbdry hdiv]

/-- Local `L^2` stability `‖cellVal v_hat - R_T v_hat‖ ≤ C * h_T * bdrySemiNorm v_hat` via
polynomial reproduction `R_T (I_T v_T) = v_T` and lifting stability on cell-zero hybrid
functions. -/
theorem norm_sub_le
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (I_T : RT_loc →ₗ[ℝ] V_loc) (bdrySemiNorm : V_loc → ℝ) {C h_T : ℝ}
    (v_hat : V_loc)
    (hcell : cellVal (I_T (cellVal v_hat)) = cellVal v_hat)
    (hbdry : normalTrace (cellVal v_hat) = bdryTrace (I_T (cellVal v_hat)))
    (hdiv : divOp (cellVal v_hat) = divRHS (I_T (cellVal v_hat)))
    (hlift : ∀ z_hat : V_loc, cellVal z_hat = 0 →
      ‖R_T z_hat‖ ≤ C * h_T * bdrySemiNorm z_hat)
    (hbdry_eq : bdrySemiNorm (I_T (cellVal v_hat) - v_hat) = bdrySemiNorm v_hat) :
    ‖cellVal v_hat - R_T v_hat‖ ≤ C * h_T * bdrySemiNorm v_hat := by
  have hzero : cellVal (I_T (cellVal v_hat) - v_hat) = 0 := by simp [map_sub, hcell]
  rw [h.sub_apply_eq_recon_sub I_T v_hat hcell hbdry hdiv, ← hbdry_eq]
  exact hlift (I_T (cellVal v_hat) - v_hat) hzero

/-- Optimal `h_T^{k+1}` approximation `‖v - R_T (I_T v)‖ ≤ C * h_T ^ (k + 1) * semiNorm v`
combining cell polynomial approximation with local `L^2` stability of `R_T`. -/
theorem interp_error_le
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (I_T : RT_loc →ₗ[ℝ] V_loc) (bdrySemiNorm : V_loc → ℝ) (semiNorm : RT_loc → ℝ)
    {C₁ C₂ C₃ h_T : ℝ} (hh : 0 ≤ h_T) (hC₂ : 0 ≤ C₂) (k : ℕ) (v : RT_loc)
    (hcell : cellVal (I_T (cellVal (I_T v))) = cellVal (I_T v))
    (hbdry : normalTrace (cellVal (I_T v)) = bdryTrace (I_T (cellVal (I_T v))))
    (hdiv : divOp (cellVal (I_T v)) = divRHS (I_T (cellVal (I_T v))))
    (hlift : ∀ z_hat : V_loc, cellVal z_hat = 0 →
      ‖R_T z_hat‖ ≤ C₂ * h_T * bdrySemiNorm z_hat)
    (hbdry_eq : bdrySemiNorm (I_T (cellVal (I_T v)) - I_T v) = bdrySemiNorm (I_T v))
    (happrox : ‖v - cellVal (I_T v)‖ ≤ C₁ * h_T ^ (k + 1) * semiNorm v)
    (htrace : bdrySemiNorm (I_T v) ≤ C₃ * h_T ^ k * semiNorm v) :
    ‖v - R_T (I_T v)‖ ≤ (C₁ + C₂ * C₃) * h_T ^ (k + 1) * semiNorm v := by
  have hstab := h.norm_sub_le I_T bdrySemiNorm (I_T v) hcell hbdry hdiv hlift hbdry_eq
  have hstab' : ‖cellVal (I_T v) - R_T (I_T v)‖ ≤ C₂ * C₃ * h_T ^ (k + 1) * semiNorm v := by
    calc ‖cellVal (I_T v) - R_T (I_T v)‖
        ≤ C₂ * h_T * bdrySemiNorm (I_T v) := hstab
      _ ≤ C₂ * h_T * (C₃ * h_T ^ k * semiNorm v) :=
          mul_le_mul_of_nonneg_left htrace (mul_nonneg hC₂ hh)
      _ = C₂ * C₃ * h_T ^ (k + 1) * semiNorm v := by rw [pow_succ']; ring
  calc ‖v - R_T (I_T v)‖
      = ‖(v - cellVal (I_T v)) + (cellVal (I_T v) - R_T (I_T v))‖ := by congr 1; abel
    _ ≤ ‖v - cellVal (I_T v)‖ + ‖cellVal (I_T v) - R_T (I_T v)‖ := norm_add_le _ _
    _ ≤ C₁ * h_T ^ (k + 1) * semiNorm v + C₂ * C₃ * h_T ^ (k + 1) * semiNorm v :=
        add_le_add happrox hstab'
    _ = (C₁ + C₂ * C₃) * h_T ^ (k + 1) * semiNorm v := by ring

/-- Gradient-subspace orthogonality `⟪R_T v_hat - cellVal v_hat, g⟫_ℝ = 0` for `g ∈ gradSub`
derived from integration by parts for `(divOp, normalTrace)` and the discrete divergence
identity for `(divRHS, bdryTrace)`. -/
theorem inner_sub_eq_zero_of_ibp
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (gradSub : Submodule ℝ RT_loc)
    (divPair : Q_loc →ₗ[ℝ] ℝ) (bdryPair : Bdry_loc →ₗ[ℝ] ℝ)
    (v_hat : V_loc)
    (hibp : ∀ g ∈ gradSub,
      ⟪R_T v_hat, g⟫_ℝ = divPair (divOp (R_T v_hat)) + bdryPair (normalTrace (R_T v_hat)))
    (hdisc : ∀ g ∈ gradSub,
      divPair (divRHS v_hat) + bdryPair (bdryTrace v_hat) = ⟪cellVal v_hat, g⟫_ℝ) :
    ∀ g ∈ gradSub, ⟪R_T v_hat - cellVal v_hat, g⟫_ℝ = 0 := by
  intro g hg
  rw [inner_sub_left, hibp g hg, h.divOp_apply v_hat, h.normalTrace_apply v_hat, hdisc g hg,
    sub_self]

/-- Polynomial consistency on `P_{k-1} = gradSub ⊕ koszulSub` (for `k ≥ 1`): when
`R_T v_hat - cellVal v_hat` is orthogonal to both `gradSub` and `koszulSub` and
`IsCompl gradSub koszulSub` inside `P_km1`, the orthogonal projections satisfy
`P_km1.starProjection (R_T v_hat) = P_km1.starProjection (cellVal v_hat)`. -/
theorem proj_eq_of_isCompl
    (h : IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal R_T)
    (P_km1 : Submodule ℝ RT_loc) [P_km1.HasOrthogonalProjection]
    (gradSub koszulSub : Submodule ℝ P_km1) (hcompl : IsCompl gradSub koszulSub)
    (v_hat : V_loc)
    (hgrad : ∀ g ∈ gradSub, ⟪R_T v_hat - cellVal v_hat, (g : RT_loc)⟫_ℝ = 0)
    (hkos : ∀ ξ ∈ koszulSub,
      koszulProj (R_T v_hat) = koszulProj (cellVal v_hat) →
        ⟪R_T v_hat - cellVal v_hat, (ξ : RT_loc)⟫_ℝ = 0) :
    P_km1.starProjection (R_T v_hat) = P_km1.starProjection (cellVal v_hat) := by
  set d : RT_loc := R_T v_hat - cellVal v_hat
  have horth : ∀ p ∈ P_km1, ⟪p, d⟫_ℝ = 0 := by
    intro p hp
    have hp' : (⟨p, hp⟩ : P_km1) ∈ gradSub ⊔ koszulSub := by
      rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hp' with ⟨g, hg, ξ, hξ, hsum⟩
    have hp_eq : p = (g : RT_loc) + (ξ : RT_loc) := congrArg Subtype.val hsum.symm
    have hg0 : ⟪d, (g : RT_loc)⟫_ℝ = 0 := hgrad g hg
    have hξ0 : ⟪d, (ξ : RT_loc)⟫_ℝ = 0 := hkos ξ hξ (h.koszulProj_apply v_hat)
    rw [real_inner_comm] at hg0 hξ0
    rw [hp_eq, inner_add_left, hg0, hξ0, add_zero]
  set q : RT_loc := P_km1.starProjection d
  have hq_norm : ⟪q, q⟫_ℝ = 0 := by
    have h1 : ⟪q, d⟫_ℝ = 0 := horth q (Submodule.starProjection_apply_mem P_km1 d)
    have h2 : ⟪d - q, q⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal
        (Submodule.starProjection_apply_mem P_km1 d) (Submodule.sub_starProjection_mem_orthogonal d)
    rw [inner_sub_left] at h2; rw [real_inner_comm] at h2; linarith
  have hproj : P_km1.starProjection d = 0 := inner_self_eq_zero.mp hq_norm
  rw [map_sub, sub_eq_zero] at hproj
  exact hproj

end IsDivPreservingRecon

end VelocityReconstruction

section VelocityReconstructionFromDoubleSaddle

variable {V_loc RT_loc Bdry_loc Q_loc G_c : Type*}
  [AddCommGroup V_loc] [Module ℝ V_loc]
  [NormedAddCommGroup RT_loc] [InnerProductSpace ℝ RT_loc]
  [AddCommGroup Bdry_loc] [Module ℝ Bdry_loc]
  [AddCommGroup Q_loc] [Module ℝ Q_loc]
  [NormedAddCommGroup G_c] [InnerProductSpace ℝ G_c]

/-- Construction of a divergence-preserving velocity reconstruction `R_T : V_loc →ₗ[ℝ] RT_loc`
from a boundary lifting `u_b : V_loc →ₗ[ℝ] RT_loc` and a family of double saddle-point
solutions on `V₀ = LinearMap.ker normalTrace`. -/
theorem isDivPreservingRecon_of_doubleSaddle
    {Q₀ : Type*} [NormedAddCommGroup Q₀] [InnerProductSpace ℝ Q₀]
    (normalTrace : RT_loc →ₗ[ℝ] Bdry_loc) (bdryTrace : V_loc →ₗ[ℝ] Bdry_loc)
    [(LinearMap.ker normalTrace).HasOrthogonalProjection]
    (divOp : RT_loc →ₗ[ℝ] Q_loc) (divRHS : V_loc →ₗ[ℝ] Q_loc)
    (koszulProj : RT_loc →ₗ[ℝ] G_c) (cellVal : V_loc →ₗ[ℝ] RT_loc)
    (u_b : V_loc →ₗ[ℝ] RT_loc)
    (hu_b : ∀ v_hat : V_loc, normalTrace (u_b v_hat) = bdryTrace v_hat)
    (divOp₀ : LinearMap.ker normalTrace →ₗ[ℝ] Q₀)
    (koszulProj₀ : LinearMap.ker normalTrace →ₗ[ℝ] G_c)
    (hdiv_ker : ∀ (w : LinearMap.ker normalTrace), divOp w = 0 → divOp₀ w = 0)
    (hkos_eq : ∀ (w : LinearMap.ker normalTrace), koszulProj₀ w = koszulProj w)
    (v₀ : V_loc →ₗ[ℝ] LinearMap.ker normalTrace)
    (ψ : V_loc → Q₀) (ζ : V_loc → G_c)
    (hsaddle : ∀ v_hat : V_loc,
      IsDoubleSaddleSolution divOp₀ koszulProj₀
        ⟨(LinearMap.ker normalTrace).starProjection (cellVal v_hat - u_b v_hat),
          Submodule.starProjection_apply_mem _ _⟩
        (divOp₀ (v₀ v_hat))
        (koszulProj (cellVal v_hat - u_b v_hat))
        (v₀ v_hat, ψ v_hat, ζ v_hat))
    (hdiv_match : ∀ v_hat : V_loc,
      divOp (u_b v_hat + (v₀ v_hat : RT_loc)) = divRHS v_hat) :
    IsDivPreservingRecon normalTrace bdryTrace divOp divRHS koszulProj cellVal
      (u_b + (LinearMap.ker normalTrace).subtype.comp v₀) := by
  refine ⟨fun v_hat ↦ ?_, hdiv_match, fun v_hat ↦ ?_, fun v_hat w hnt hdiv hkos ↦ ?_⟩
  · simp [hu_b v_hat]
  · have hkos_s := (hsaddle v_hat).constraint₂_eq
    dsimp only at hkos_s; rw [hkos_eq, map_sub] at hkos_s; simp [hkos_s]
  · let w₀ : LinearMap.ker normalTrace := ⟨w, hnt⟩
    have hvar := (hsaddle v_hat).variational w₀
    dsimp only at hvar
    rw [hdiv_ker w₀ hdiv, hkos_eq w₀, hkos, inner_zero_left, inner_zero_left,
      add_zero, add_zero] at hvar
    have horth := Submodule.sub_starProjection_mem_orthogonal
      (K := LinearMap.ker normalTrace) (cellVal v_hat - u_b v_hat)
    have h0 : ⟪w, (cellVal v_hat - u_b v_hat) -
        (LinearMap.ker normalTrace).starProjection (cellVal v_hat - u_b v_hat)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal w₀.property horth
    rw [inner_sub_right, sub_eq_zero] at h0
    have h0' : ⟪(LinearMap.ker normalTrace).starProjection (cellVal v_hat - u_b v_hat), w⟫_ℝ =
        ⟪cellVal v_hat - u_b v_hat, w⟫_ℝ := by simpa only [real_inner_comm] using h0.symm
    have hvar' : ⟪(v₀ v_hat : RT_loc), w⟫_ℝ = ⟪cellVal v_hat - u_b v_hat, w⟫_ℝ :=
      hvar.trans h0'
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Submodule.coe_subtype,
      Function.comp_apply]
    rw [inner_add_left, hvar', inner_sub_left]; ring

end VelocityReconstructionFromDoubleSaddle

/-! ### 3. Global `L^r` Stability Aggregation -/

section GlobalLrAggregation

/-- Global `ℓ^r`-aggregated Lebesgue norm `(∑ i, |u i| ^ r) ^ (1 / r)` over a finite index
type `ι`. -/
@[expose] def globalLrNorm {ι : Type*} [Fintype ι] (r : ℝ) (u : ι → ℝ) : ℝ :=
  (∑ i : ι, |u i| ^ r) ^ (1 / r)

/-- Definitional unfolding of `globalLrNorm`. -/
theorem globalLrNorm_def {ι : Type*} [Fintype ι] (r : ℝ) (u : ι → ℝ) :
    globalLrNorm r u = (∑ i : ι, |u i| ^ r) ^ (1 / r) := rfl

@[simp, grind =]
theorem globalLrNorm_apply {ι : Type*} [Fintype ι] (r : ℝ) (u : ι → ℝ) :
    globalLrNorm r u = (∑ i : ι, |u i| ^ r) ^ (1 / r) := rfl

/-- `globalLrNorm r u` is always nonnegative. -/
theorem globalLrNorm_nonneg {ι : Type*} [Fintype ι] (r : ℝ) (u : ι → ℝ) :
    0 ≤ globalLrNorm r u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r) (1 / r)

/-- For `r = 2`, `globalLrNorm 2 u` coincides with `brokenNorm u`. -/
theorem globalLrNorm_eq_brokenNorm {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    globalLrNorm 2 u = brokenNorm u := by
  rw [globalLrNorm_def, brokenNorm_def, brokenNormSq_def, Real.sqrt_eq_rpow]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.rpow_two, sq_abs]

/-- Discrete `ℓ^2`-to-`ℓ^r` embedding for `2 ≤ r`: `globalLrNorm r u ≤ brokenNorm u`. -/
theorem globalLrNorm_le_brokenNorm_of_two_le {ι : Type*} [Fintype ι] {r : ℝ} (hr : 2 ≤ r)
    (u : ι → ℝ) :
    globalLrNorm r u ≤ brokenNorm u := by
  have hr_pos : 0 < r := by linarith
  set S : ℝ := brokenNorm u
  have hS : 0 ≤ S := brokenNorm_nonneg u
  by_cases hS0 : S = 0
  · have hu0 : ∀ i : ι, u i = 0 := brokenNorm_eq_zero_iff.mp hS0
    rw [globalLrNorm_def, hS0]
    have hsum : ∑ i : ι, |u i| ^ r = 0 := Finset.sum_eq_zero fun i _ ↦ by
      simp [hu0 i, Real.zero_rpow hr_pos.ne']
    rw [hsum, Real.zero_rpow (one_div_pos.mpr hr_pos).ne']
  · have hS_pos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    have hterm : ∀ i : ι, (|u i| / S) ^ r ≤ (|u i| / S) ^ 2 := fun i ↦ by
      by_cases hui : u i = 0
      · simp [hui, Real.zero_rpow hr_pos.ne']
      · have hpos : 0 < |u i| / S := div_pos (abs_pos.mpr hui) hS_pos
        have hle1 : |u i| / S ≤ 1 := (div_le_one hS_pos).mpr (abs_localNorm_le_brokenNorm u i)
        calc (|u i| / S) ^ r ≤ (|u i| / S) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hpos hle1 hr
          _ = (|u i| / S) ^ 2 := Real.rpow_two _
    have hsum_le : ∑ i : ι, (|u i| / S) ^ r ≤ 1 := by
      calc ∑ i : ι, (|u i| / S) ^ r
          ≤ ∑ i : ι, (|u i| / S) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : ι, u i ^ 2) / S ^ 2 := by simp only [div_pow, sq_abs, ← Finset.sum_div]
        _ = 1 := by rw [← brokenNormSq_def, ← brokenNorm_sq u, div_self (pow_ne_zero 2 hS0)]
    have hpow : (∑ i : ι, |u i| ^ r) ≤ S ^ r := by
      have hdiv_sum : (∑ i : ι, |u i| ^ r) / S ^ r = ∑ i : ι, (|u i| / S) ^ r := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ (Real.div_rpow (abs_nonneg _) hS r).symm
      rw [← div_le_one (Real.rpow_pos_of_pos hS_pos r), hdiv_sum]; exact hsum_le
    calc globalLrNorm r u
        = (∑ i : ι, |u i| ^ r) ^ (1 / r) := globalLrNorm_def r u
      _ ≤ (S ^ r) ^ (1 / r) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r) hpow
          (one_div_nonneg.mpr hr_pos.le)
      _ = S := by rw [one_div, Real.rpow_rpow_inv hS hr_pos.ne']

private lemma norm_toLp_eq_globalLrNorm {ι : Type*} [Fintype ι] {r : ℝ} (hr : 1 ≤ r)
    (u : ι → ℝ) :
    ‖(WithLp.toLp (ENNReal.ofReal r) u : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ))‖ =
      globalLrNorm r u := by
  have hr_pos : 0 < r := by linarith
  have hp_pos : 0 < (ENNReal.ofReal r).toReal := by
    rw [ENNReal.toReal_ofReal hr_pos.le]; exact hr_pos
  rw [PiLp.norm_eq_sum hp_pos]; simp [ENNReal.toReal_ofReal hr_pos.le]

private lemma globalLrNorm_add_le {ι : Type*} [Fintype ι] {r : ℝ} (hr : 1 ≤ r) (u v : ι → ℝ) :
    globalLrNorm r (u + v) ≤ globalLrNorm r u + globalLrNorm r v := by
  have hfact : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  rw [← norm_toLp_eq_globalLrNorm hr, ← norm_toLp_eq_globalLrNorm hr,
    ← norm_toLp_eq_globalLrNorm hr]
  exact norm_add_le (WithLp.toLp (ENNReal.ofReal r) u) (WithLp.toLp (ENNReal.ofReal r) v)

private lemma globalLrNorm_le_of_abs_le {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    {u v : ι → ℝ} (h : ∀ i, |u i| ≤ |v i|) :
    globalLrNorm r u ≤ globalLrNorm r v := by
  rw [globalLrNorm_def, globalLrNorm_def]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (h i) hr.le)
    (one_div_nonneg.mpr hr.le)

/-- Discrete Hölder aggregation for `0 < r ≤ 2`: if `|u K| ≤ vol K ^ (1 / r - 1 / 2) * |w K|`,
then `globalLrNorm r u ≤ (∑ K, vol K) ^ (1 / r - 1 / 2) * brokenNorm w`. -/
theorem globalLrNorm_le_mul_brokenNorm_of_le_two {ι : Type*} [Fintype ι] {r : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2) {vol u w : ι → ℝ}
    (hvol : ∀ i, 0 ≤ vol i)
    (h : ∀ i, |u i| ≤ vol i ^ (1 / r - 1 / 2) * |w i|) :
    globalLrNorm r u ≤ (∑ i : ι, vol i) ^ (1 / r - 1 / 2) * brokenNorm w := by
  by_cases hr_eq : r = 2
  · subst hr_eq
    have hexp : (1 : ℝ) / 2 - 1 / 2 = 0 := by ring
    simp only [hexp, Real.rpow_zero, one_mul] at h ⊢
    rw [globalLrNorm_eq_brokenNorm]; exact brokenNorm_le_of_abs_le h
  · have hr_lt : r < 2 := lt_of_le_of_ne hr2 hr_eq
    let p : ℝ := 2 / r
    let q : ℝ := 2 / (2 - r)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hr0).mpr hr_lt, ?_⟩
      dsimp [p, q]; field_simp [hr0.ne', show 2 - r ≠ 0 by linarith]; ring
    set V : ℝ := ∑ i : ι, vol i
    set W2 : ℝ := ∑ i : ι, |w i| ^ 2
    have hV : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ hvol i
    have hW2 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_le : ∑ i : ι, |u i| ^ r ≤ V ^ (1 - r / 2) * W2 ^ (r / 2) := by
      have hterm : ∑ i : ι, |u i| ^ r ≤ ∑ i : ι, vol i ^ (1 - r / 2) * |w i| ^ r := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpow := Real.rpow_le_rpow (abs_nonneg _) (h i) hr0.le
        rw [Real.mul_rpow (Real.rpow_nonneg (hvol i) _) (abs_nonneg _),
          ← Real.rpow_mul (hvol i)] at hpow
        have hexp : (1 / r - 1 / 2) * r = 1 - r / 2 := by field_simp [hr0.ne']
        rwa [hexp] at hpow
      have hh := Real.inner_le_Lp_mul_Lq Finset.univ
        (fun i ↦ vol i ^ (1 - r / 2)) (fun i ↦ |w i| ^ r) hpq.symm
      have hvol_norm : (∑ i : ι, |(vol i ^ (1 - r / 2))| ^ q) ^ (1 / q) = V ^ (1 - r / 2) := by
        have hsimp : ∑ i : ι, |(vol i ^ (1 - r / 2))| ^ q = V := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_of_nonneg (Real.rpow_nonneg (hvol i) _), ← Real.rpow_mul (hvol i)]
          have hq_exp : (1 - r / 2) * q = 1 := by
            dsimp [q]; field_simp [show 2 - r ≠ 0 by linarith]
          rw [hq_exp, Real.rpow_one]
        have h1q : 1 / q = 1 - r / 2 := by
          dsimp [q]; field_simp [show 2 - r ≠ 0 by linarith]
        rw [hsimp, h1q]
      have hw_norm : (∑ i : ι, |(|w i| ^ r)| ^ p) ^ (1 / p) = W2 ^ (r / 2) := by
        have hsimp : ∑ i : ι, |(|w i| ^ r)| ^ p = W2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r), ← Real.rpow_mul (abs_nonneg _)]
          have hp_exp : r * p = 2 := by dsimp [p]; field_simp [hr0.ne']
          rw [hp_exp, Real.rpow_two]
        have h1p : 1 / p = r / 2 := by dsimp [p]; field_simp [hr0.ne']
        rw [hsimp, h1p]
      calc ∑ i : ι, |u i| ^ r
          ≤ ∑ i : ι, vol i ^ (1 - r / 2) * |w i| ^ r := hterm
        _ ≤ V ^ (1 - r / 2) * W2 ^ (r / 2) := by rwa [hvol_norm, hw_norm] at hh
    have hV_mul : (V ^ (1 - r / 2)) ^ (1 / r) = V ^ (1 / r - 1 / 2) := by
      rw [← Real.rpow_mul hV]; congr 1; field_simp [hr0.ne']
    have hW_mul : (W2 ^ (r / 2)) ^ (1 / r) = brokenNorm w := by
      rw [← Real.rpow_mul hW2, brokenNorm_def, brokenNormSq_def, Real.sqrt_eq_rpow]
      have h2 : (r / 2) * (1 / r) = 1 / 2 := by field_simp [hr0.ne']
      rw [h2]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sq_abs]
    calc globalLrNorm r u
        = (∑ i : ι, |u i| ^ r) ^ (1 / r) := globalLrNorm_def r u
      _ ≤ (V ^ (1 - r / 2) * W2 ^ (r / 2)) ^ (1 / r) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r) hsum_le
          (one_div_nonneg.mpr hr0.le)
      _ = (V ^ (1 - r / 2)) ^ (1 / r) * (W2 ^ (r / 2)) ^ (1 / r) :=
          Real.mul_rpow (Real.rpow_nonneg hV _) (Real.rpow_nonneg hW2 _)
      _ = V ^ (1 / r - 1 / 2) * brokenNorm w := by rw [hV_mul, hW_mul]

/-- Global `L^r` stability aggregation for general `r ≥ 1` and inverse-scaling exponent `α`:
combining local inverse scaling `h_T ^ α` (`α ≥ 0` for `r ≥ 2`) and an abstract discrete Sobolev
bound (`2 ≤ r`) with Hölder scaling from `L^2` stability (`1 ≤ r ≤ 2`) yields
`globalLrNorm r reconLr ≤ C * hhoNorm1`. -/
theorem global_lr_norm_le_of_local_bounds {Cell Face : Type*} [Fintype Cell] [Nonempty Cell]
    (M : PolytopalMesh Cell Face) {r α : ℝ} (hr1 : 1 ≤ r) (hα : 2 ≤ r → 0 ≤ α)
    {reconLr reconL2 cellLr bdryNorm cellVol : Cell → ℝ}
    {C₁ C₂ C_sob hhoNorm1 : ℝ}
    (hC₁ : 0 ≤ C₁) (hhho : 0 ≤ hhoNorm1)
    (hvol : ∀ K, 0 ≤ cellVol K)
    (hinv_res : 2 ≤ r → ∀ K,
      |reconLr K| ≤ C₁ * M.cellDiam K ^ α * |bdryNorm K| + |cellLr K|)
    (hsob : 2 ≤ r → globalLrNorm r cellLr ≤ C_sob * hhoNorm1)
    (hbdry : brokenNorm bdryNorm ≤ hhoNorm1)
    (hholder : r ≤ 2 → ∀ K,
      |reconLr K| ≤ cellVol K ^ (1 / r - 1 / 2) * |reconL2 K|)
    (hl2 : brokenNorm reconL2 ≤ C₂ * hhoNorm1) :
    globalLrNorm r reconLr ≤
      (max (C₁ * M.meshSize ^ α + C_sob)
        ((∑ K, cellVol K) ^ (1 / r - 1 / 2) * C₂)) * hhoNorm1 := by
  have hr0 : 0 < r := by linarith
  by_cases hr2 : 2 ≤ r
  · have hexp_nonneg : 0 ≤ α := hα hr2
    let scaleBdry : Cell → ℝ := fun K ↦ C₁ * M.cellDiam K ^ α * |bdryNorm K|
    let absCell : Cell → ℝ := fun K ↦ |cellLr K|
    have hpt : ∀ K, |reconLr K| ≤ |(scaleBdry + absCell) K| := fun K ↦ by
      have hpos : 0 ≤ scaleBdry K + absCell K :=
        add_nonneg (mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg (M.cellDiam_pos K).le _))
          (abs_nonneg _)) (abs_nonneg _)
      rw [Pi.add_apply, abs_of_nonneg hpos]; exact hinv_res hr2 K
    have hscale_broken : brokenNorm scaleBdry ≤
        C₁ * M.meshSize ^ α * brokenNorm bdryNorm := by
      refine brokenNorm_le_mul_meshSize_rpow M hC₁ hexp_nonneg fun K ↦ ?_
      have hpos : 0 ≤ scaleBdry K :=
        mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg (M.cellDiam_pos K).le _)) (abs_nonneg _)
      rw [abs_of_nonneg hpos]
    have h1 : globalLrNorm r scaleBdry ≤ C₁ * M.meshSize ^ α * hhoNorm1 := by
      calc globalLrNorm r scaleBdry
          ≤ brokenNorm scaleBdry := globalLrNorm_le_brokenNorm_of_two_le hr2 scaleBdry
        _ ≤ C₁ * M.meshSize ^ α * brokenNorm bdryNorm := hscale_broken
        _ ≤ C₁ * M.meshSize ^ α * hhoNorm1 :=
            mul_le_mul_of_nonneg_left hbdry
              (mul_nonneg hC₁ (Real.rpow_nonneg M.meshSize_pos.le _))
    have h2 : globalLrNorm r absCell ≤ C_sob * hhoNorm1 := by
      have heq : globalLrNorm r absCell = globalLrNorm r cellLr := by simp [absCell]
      rw [heq]; exact hsob hr2
    have htot : globalLrNorm r reconLr ≤
        (C₁ * M.meshSize ^ α + C_sob) * hhoNorm1 := by
      calc globalLrNorm r reconLr
          ≤ globalLrNorm r (scaleBdry + absCell) := globalLrNorm_le_of_abs_le hr0 hpt
        _ ≤ globalLrNorm r scaleBdry + globalLrNorm r absCell :=
            globalLrNorm_add_le hr1 scaleBdry absCell
        _ ≤ C₁ * M.meshSize ^ α * hhoNorm1 + C_sob * hhoNorm1 :=
            add_le_add h1 h2
        _ = (C₁ * M.meshSize ^ α + C_sob) * hhoNorm1 := by ring
    exact htot.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hhho)
  · push Not at hr2
    have htot : globalLrNorm r reconLr ≤
        ((∑ K, cellVol K) ^ (1 / r - 1 / 2) * C₂) * hhoNorm1 := by
      calc globalLrNorm r reconLr
          ≤ (∑ K, cellVol K) ^ (1 / r - 1 / 2) * brokenNorm reconL2 :=
            globalLrNorm_le_mul_brokenNorm_of_le_two hr0 hr2.le hvol (hholder hr2.le)
        _ ≤ (∑ K, cellVol K) ^ (1 / r - 1 / 2) * (C₂ * hhoNorm1) :=
            mul_le_mul_of_nonneg_left hl2
              (Real.rpow_nonneg (Finset.sum_nonneg fun K _ ↦ hvol K) _)
        _ = ((∑ K, cellVol K) ^ (1 / r - 1 / 2) * C₂) * hhoNorm1 := by ring
    exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hhho)

/-- Global `L^r` stability aggregation in arbitrary spatial dimension `d : ℕ` for general
`r ≥ 1` satisfying the Sobolev exponent condition `((d : ℝ) - 2) * r ≤ 2 * d` when `2 ≤ r`
(automatic for `d ≤ 2`, and `r ≤ 2d / (d - 2)` for `d ≥ 3`), with inverse scaling exponent
`1 + d * (1 / r - 1 / 2)`. -/
theorem global_lr_norm_le_of_local_bounds_dim {Cell Face : Type*} [Fintype Cell] [Nonempty Cell]
    (M : PolytopalMesh Cell Face) (d : ℕ) {r : ℝ} (hr1 : 1 ≤ r)
    (hrd : 2 ≤ r → ((d : ℝ) - 2) * r ≤ 2 * d)
    {reconLr reconL2 cellLr bdryNorm cellVol : Cell → ℝ}
    {C₁ C₂ C_sob hhoNorm1 : ℝ}
    (hC₁ : 0 ≤ C₁) (hhho : 0 ≤ hhoNorm1)
    (hvol : ∀ K, 0 ≤ cellVol K)
    (hinv_res : 2 ≤ r → ∀ K,
      |reconLr K| ≤
        C₁ * M.cellDiam K ^ (1 + (d : ℝ) * (1 / r - 1 / 2)) * |bdryNorm K| + |cellLr K|)
    (hsob : 2 ≤ r → globalLrNorm r cellLr ≤ C_sob * hhoNorm1)
    (hbdry : brokenNorm bdryNorm ≤ hhoNorm1)
    (hholder : r ≤ 2 → ∀ K,
      |reconLr K| ≤ cellVol K ^ (1 / r - 1 / 2) * |reconL2 K|)
    (hl2 : brokenNorm reconL2 ≤ C₂ * hhoNorm1) :
    globalLrNorm r reconLr ≤
      (max (C₁ * M.meshSize ^ (1 + (d : ℝ) * (1 / r - 1 / 2)) + C_sob)
        ((∑ K, cellVol K) ^ (1 / r - 1 / 2) * C₂)) * hhoNorm1 := by
  refine global_lr_norm_le_of_local_bounds M hr1 (fun hr2 ↦ ?_) hC₁ hhho hvol hinv_res hsob hbdry
    hholder hl2
  have hr0 : 0 < r := by linarith
  have hle := hrd hr2
  have hnum : 0 ≤ 2 * (d : ℝ) - ((d : ℝ) - 2) * r := sub_nonneg.mpr hle
  have hdiv : 0 ≤ (2 * (d : ℝ) - ((d : ℝ) - 2) * r) / (2 * r) :=
    div_nonneg hnum (by positivity)
  have heq : 1 + (d : ℝ) * (1 / r - 1 / 2) = (2 * (d : ℝ) - ((d : ℝ) - 2) * r) / (2 * r) := by
    field_simp [hr0.ne']
    ring
  rwa [heq]

end GlobalLrAggregation

end PaperLib.NumericalAnalysis.HybridHighOrder

end
