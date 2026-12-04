module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.SubspaceFactored
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Constant Nullspace Strong Convexity (CNSC), PL Inequality, and Gradient Descent Rates

Coordinate-free Hilbert-space theory and finite-dimensional separation witnesses for Constant
Nullspace Strong Convexity (CNSC):

1. **CNSC and $L$-Smoothness (`Optimization.IsCnsc`, `Optimization.IsLSmooth`)**:
   - `C²` subspace-factored objectives `f : E → ℝ` along a closed linear subspace `Φ ≤ E` with
     `m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ` for all `v ∈ Φ` (`m ≥ 0`).
   - Bidirectional bridges between `Optimization.IsLSmooth`, `TauCeti.HasLipschitzGrad`, and
     global operator-norm bounds `‖TauCeti.hessianOperator f y‖ ≤ L`, plus the curvature-smoothness
     inequality `m ≤ L` on nontrivial subspaces `Φ ≠ ⊥`.
2. **Directional Second-Order Taylor, Projected Minimizer, PL Inequality & GD Linear Rate**:
   - `Optimization.directional_second_order_taylor`,
     `Optimization.IsCnsc.sub_ge_inner_add_half_norm_sq`,
     `Optimization.IsCnsc.convexOn`, `Optimization.IsCnsc.existsUnique_projected_isMinOn`,
     `Optimization.IsCnsc.isMinOn_iff_starProjection_eq`,
     `Optimization.IsCnsc.sub_le_inv_two_mul_norm_grad_sq`,
     `Optimization.IsCnsc.pl_ineq`, and `Optimization.IsCnsc.isPolyakLojasiewicz`.
   - `Optimization.constStepGdIter`,
     `Optimization.IsCnsc.starProjection_orthogonal_constStepGdIter`,
     `Optimization.IsCnsc.constStepGdIter_sub_isMinOn_step`,
     `Optimization.IsCnsc.constStepGdIter_sub_isMinOn_le`, and
     `Optimization.IsCnsc.norm_starProjection_constStepGdIter_sub_sq_le`.
3. **Rank-2 CNSC Separation Witness on $\mathbb{R}^4$**:
   - `Optimization.exists_fin4_rank2_cnsc_witness` exhibiting a non-quadratic `C²` objective on a
     proper nontrivial 2-dimensional subspace `Φ ≤ ℝ^4` (`Φ ≠ ⊥`, `Φ ≠ ⊤`) that is CNSC (`m = 2`)
     and `5`-smooth, fails full-space `μ`-strong convexity for every `μ > 0`, satisfies global PL,
     and converges at geometric rate `(3 / 5) ^ k` under gradient descent while preserving `Φᗮ`.

## Main declarations

- `Optimization.IsCnsc`, `Optimization.isCnsc_def`, `Optimization.isCnsc_iff`,
  `Optimization.isCnsc_iff_starProjection`, `Optimization.IsCnsc.le_of_isLSmooth`.
- `Optimization.IsLSmooth`, `Optimization.isLSmooth_def`, `Optimization.isLSmooth_iff`,
  `Optimization.isLSmooth_iff_lipschitz`,
  `Optimization.isLSmooth_of_norm_hessianOperator_le`.
- `Optimization.directional_second_order_taylor`,
  `Optimization.IsCnsc.sub_ge_inner_add_half_norm_sq`, `Optimization.IsCnsc.convexOn`,
  `Optimization.IsCnsc.existsUnique_projected_isMinOn`,
  `Optimization.IsCnsc.isMinOn_iff_starProjection_eq`,
  `Optimization.IsCnsc.sub_le_inv_two_mul_norm_grad_sq`, `Optimization.IsCnsc.pl_ineq`,
  `Optimization.IsCnsc.isPolyakLojasiewicz`.
- `Optimization.constStepGdIter`, `Optimization.constStepGdIter_eq_iterate`,
  `Optimization.IsCnsc.starProjection_orthogonal_constStepGdIter`,
  `Optimization.IsCnsc.constStepGdIter_sub_isMinOn_step`,
  `Optimization.IsCnsc.constStepGdIter_sub_isMinOn_le`,
  `Optimization.IsCnsc.norm_starProjection_constStepGdIter_sub_sq_le`.
- `Optimization.exists_fin4_rank2_cnsc_witness`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

private lemma contDiff_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hf2.fderiv_right (m := 1) le_rfl)

private lemma gradient_eq_zero_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f) {z : E}
    (hz : IsMinOn f Set.univ z) : gradient f z = 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ z + t • gradient f z) (gradient f z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient f z)).const_add z
  have hg : HasGradientAt f (gradient f z) z := (hf z).hasGradientAt
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (z + t • gradient f z))
      ⟪gradient f z, gradient f z⟫_ℝ 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
  by_contra hne
  have hpos : 0 < ‖gradient f z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [← real_inner_self_eq_norm_sq] at hpos
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (z + t • gradient f z) - f z))
      (𝓝[≠] 0) (𝓝 ⟪gradient f z, gradient f z⟫_ℝ) := by
    simpa [smul_eq_mul] using hd0.tendsto_slope_zero
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ * (f (z + t • gradient f z) - f z) :=
    hlim.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let t : ℝ := -(δ / 2)
  have ht_dist : dist t 0 < δ := by
    simp only [t, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have ht_ne : t ≠ 0 := by dsimp [t]; linarith
  have ht_neg : t < 0 := by dsimp [t]; linarith
  have hgt : 0 < t⁻¹ * (f (z + t • gradient f z) - f z) := hball ht_dist ht_ne
  have hle : f z ≤ f (z + t • gradient f z) := hz (mem_univ _)
  have hneg_prod : t⁻¹ * (f (z + t • gradient f z) - f z) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht_neg.le) (sub_nonneg.mpr hle)
  linarith

/-! ### 1. Constant Nullspace Strong Convexity and $L$-Smoothness -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A functional `f : E → ℝ` satisfies **Constant Nullspace Strong Convexity (CNSC)** with
modulus `m ≥ 0` on `Φ` if `f` is `C²`, subspace-factored along `Φ`, and `m`-strongly convex along
`Φ` (`m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ` for all `y : E` and `v ∈ Φ`). -/
def IsCnsc (f : E → ℝ) (Φ : Submodule ℝ E) [Φ.HasOrthogonalProjection] (m : ℝ) : Prop :=
  0 ≤ m ∧ ContDiff ℝ 2 f ∧ IsSubspaceFactored f Φ ∧
    ∀ y : E, ∀ v ∈ Φ, m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ

/-- Definitional unfolding of `Optimization.IsCnsc`. -/
theorem isCnsc_def (f : E → ℝ) (Φ : Submodule ℝ E) [Φ.HasOrthogonalProjection] (m : ℝ) :
    IsCnsc f Φ m =
      (0 ≤ m ∧ ContDiff ℝ 2 f ∧ IsSubspaceFactored f Φ ∧
        ∀ y : E, ∀ v ∈ Φ, m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ) := rfl

/-- Characterization of `Optimization.IsCnsc`. -/
@[simp, grind =]
theorem isCnsc_iff {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] {m : ℝ} :
    IsCnsc f Φ m ↔
      0 ≤ m ∧ ContDiff ℝ 2 f ∧ IsSubspaceFactored f Φ ∧
        ∀ y : E, ∀ v ∈ Φ, m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ := Iff.rfl

namespace IsCnsc

/-- Nonnegativity of the CNSC strong-convexity modulus `0 ≤ m`. -/
theorem nonneg {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] {m : ℝ}
    (h : IsCnsc f Φ m) : 0 ≤ m := h.1

/-- `C²` regularity of a CNSC objective `f`. -/
theorem contDiff {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] {m : ℝ}
    (h : IsCnsc f Φ m) : ContDiff ℝ 2 f := h.2.1

/-- Ambient differentiability of a CNSC objective `f`. -/
theorem differentiable {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] {m : ℝ}
    (h : IsCnsc f Φ m) : Differentiable ℝ f := h.contDiff.differentiable (by norm_num)

/-- Subspace factorization of a CNSC objective `f` along `Φ`. -/
theorem isSubspaceFactored {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] {m : ℝ}
    (h : IsCnsc f Φ m) : IsSubspaceFactored f Φ := h.2.2.1

/-- Lower quadratic Hessian bound `m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ` on `Φ`. -/
theorem inner_hessian_ge_of_mem {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection]
    {m : ℝ} (h : IsCnsc f Φ m) (y : E) {v : E} (hv : v ∈ Φ) :
    m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ := h.2.2.2 y v hv

/-- Nullspace Hessian annihilation: `TauCeti.hessianOperator f y u = 0` for `u ∈ Φᗮ`. -/
theorem hessian_apply_eq_zero_of_mem_orthogonal {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m : ℝ} (h : IsCnsc f Φ m) (y : E) {u : E} (hu : u ∈ Φᗮ) :
    TauCeti.hessianOperator f y u = 0 :=
  h.isSubspaceFactored.hessianOperator_apply_eq_zero_of_mem_orthogonal h.contDiff hu y

/-- Gradient containment `gradient f y ∈ Φ` for a CNSC objective `f`. -/
theorem gradient_mem {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] {m : ℝ}
    (h : IsCnsc f Φ m) (y : E) : gradient f y ∈ Φ :=
  h.isSubspaceFactored.gradient_mem (h.differentiable y)

/-- Ambient-space quadratic curvature bound
`m * ‖Φ.starProjection w‖ ^ 2 ≤ ⟪w, TauCeti.hessianOperator f y w⟫_ℝ` for every `w : E`. -/
theorem inner_hessian_ge_starProjection {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m : ℝ} (h : IsCnsc f Φ m) (y w : E) :
    m * ‖Φ.starProjection w‖ ^ 2 ≤ ⟪w, TauCeti.hessianOperator f y w⟫_ℝ := by
  let v := Φ.starProjection w
  let u := w - v
  have hv : v ∈ Φ := Φ.starProjection_apply_mem w
  have hu : u ∈ Φᗮ := Φ.sub_starProjection_mem_orthogonal w
  have hw_eq : w = v + u := (add_sub_cancel v w).symm
  have hHu : TauCeti.hessianOperator f y u = 0 := h.hessian_apply_eq_zero_of_mem_orthogonal y hu
  have hHv_mem : TauCeti.hessianOperator f y v ∈ Φ :=
    h.isSubspaceFactored.hessianOperator_apply_mem h.contDiff y v
  have huHv : ⟪u, TauCeti.hessianOperator f y v⟫_ℝ = 0 :=
    real_inner_comm (TauCeti.hessianOperator f y v) u ▸ (Φ.mem_orthogonal u).mp hu _ hHv_mem
  have hquad :
      ⟪w, TauCeti.hessianOperator f y w⟫_ℝ = ⟪v, TauCeti.hessianOperator f y v⟫_ℝ := by
    conv_lhs => rw [hw_eq]
    rw [map_add, hHu, add_zero, inner_add_left, huHv, add_zero]
  rw [hquad]
  exact h.inner_hessian_ge_of_mem y hv

/-- Monotonicity of `IsCnsc` in the strong convexity modulus `0 ≤ m' ≤ m`. -/
theorem mono {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] {m m' : ℝ}
    (h : IsCnsc f Φ m) (hm' : 0 ≤ m') (hmm' : m' ≤ m) : IsCnsc f Φ m' :=
  ⟨hm', h.contDiff, h.isSubspaceFactored, fun y v hv ↦
    (mul_le_mul_of_nonneg_right hmm' (sq_nonneg ‖v‖)).trans (h.inner_hessian_ge_of_mem y hv)⟩

end IsCnsc

/-- Equivalent ambient-space formulation of `Optimization.IsCnsc` in terms of
`m * ‖Φ.starProjection w‖ ^ 2 ≤ ⟪w, TauCeti.hessianOperator f y w⟫_ℝ`. -/
theorem isCnsc_iff_starProjection {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m : ℝ} :
    IsCnsc f Φ m ↔
      0 ≤ m ∧ ContDiff ℝ 2 f ∧ IsSubspaceFactored f Φ ∧
        ∀ y w : E, m * ‖Φ.starProjection w‖ ^ 2 ≤ ⟪w, TauCeti.hessianOperator f y w⟫_ℝ := by
  refine ⟨fun h ↦ ⟨h.nonneg, h.contDiff, h.isSubspaceFactored, h.inner_hessian_ge_starProjection⟩,
    fun ⟨hm, hf2, hsf, hquad⟩ ↦ ⟨hm, hf2, hsf, fun y v hv ↦ ?_⟩⟩
  simpa only [Φ.starProjection_eq_self_iff.mpr hv] using hquad y v

/-- A functional `f : E → ℝ` is **$L$-smooth** (`L > 0`) if `TauCeti.HasLipschitzGrad L f
(gradient f)` holds. -/
def IsLSmooth (f : E → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f)

/-- Definitional unfolding of `Optimization.IsLSmooth`. -/
theorem isLSmooth_def (f : E → ℝ) (L : ℝ) :
    IsLSmooth f L = (0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f)) := rfl

/-- Characterization of `Optimization.IsLSmooth`. -/
@[simp, grind =]
theorem isLSmooth_iff {f : E → ℝ} {L : ℝ} :
    IsLSmooth f L ↔ 0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) := Iff.rfl

/-- Equivalent Lipschitz-gradient characterization of `Optimization.IsLSmooth`. -/
theorem isLSmooth_iff_lipschitz {f : E → ℝ} {L : ℝ} :
    IsLSmooth f L ↔
      0 < L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  rw [isLSmooth_iff, TauCeti.hasLipschitzGrad_iff]
  refine ⟨fun ⟨hL, _, hfd, hlip⟩ ↦ ⟨hL, fun x ↦ (hfd x).differentiableAt, hlip⟩,
    fun ⟨hL, hdiff, hlip⟩ ↦ ⟨hL, hL.le, fun x ↦ (hdiff x).hasGradientAt.hasFDerivAt, hlip⟩⟩

namespace IsLSmooth

/-- Positivity of the smoothness constant `0 < L`. -/
theorem pos {f : E → ℝ} {L : ℝ} (h : IsLSmooth f L) : 0 < L := h.1

/-- Nonnegativity of the smoothness constant `0 ≤ L`. -/
theorem nonneg {f : E → ℝ} {L : ℝ} (h : IsLSmooth f L) : 0 ≤ L := h.1.le

/-- `TauCeti.HasLipschitzGrad L f (gradient f)` witness extracted from `IsLSmooth`. -/
theorem hasLipschitzGrad {f : E → ℝ} {L : ℝ} (h : IsLSmooth f L) :
    TauCeti.HasLipschitzGrad L f (gradient f) := h.2

/-- Ambient differentiability of an `L`-smooth objective `f`. -/
theorem differentiable {f : E → ℝ} {L : ℝ} (h : IsLSmooth f L) : Differentiable ℝ f :=
  (isLSmooth_iff_lipschitz.mp h).2.1

/-- `L`-Lipschitz gradient bound `‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖`. -/
theorem lipschitz {f : E → ℝ} {L : ℝ} (h : IsLSmooth f L) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := h.2.lipschitz x y

/-- Quadratic descent lemma: `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_div_norm_sq {f : E → ℝ} {L : ℝ} (h : IsLSmooth f L) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  h.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- Operator norm bound `‖TauCeti.hessianOperator f y‖ ≤ L` for `C²` `L`-smooth objectives. -/
theorem norm_hessianOperator_le {f : E → ℝ} {L : ℝ} (h : IsLSmooth f L) (hf2 : ContDiff ℝ 2 f)
    (y : E) : ‖TauCeti.hessianOperator f y‖ ≤ L := by
  have hH : HasFDerivAt (gradient f) (TauCeti.hessianOperator f y) y :=
    hf2.contDiffAt.hasFDerivAt_gradient
  exact ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun w ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have hderiv :
        HasDerivAt (fun t : ℝ ↦ gradient f (y + t • w)) (TauCeti.hessianOperator f y w) 0 := by
      simpa [Function.comp_def] using hH.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient f (y + t • w) - gradient f y))
        (𝓝[≠] 0) (𝓝 (TauCeti.hessianOperator f y w)) := by
      simpa only [zero_add, zero_smul, add_zero] using hderiv.tendsto_slope_zero
    have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        ‖t⁻¹ • (gradient f (y + t • w) - gradient f y)‖ ≤ L * ‖w‖ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [norm_smul, norm_inv, Real.norm_eq_abs]
      have hlip := h.lipschitz (y + t • w) y
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
      have ht_pos : 0 < |t| := abs_pos.mpr ht
      calc
        |t|⁻¹ * ‖gradient f (y + t • w) - gradient f y‖
            ≤ |t|⁻¹ * (L * (|t| * ‖w‖)) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht_pos.le)
        _ = L * ‖w‖ := by field_simp [ht_pos.ne']
    exact le_of_tendsto hlim.norm hbound

end IsLSmooth

/-- Mean-value characterization: a `C²` functional with `‖TauCeti.hessianOperator f y‖ ≤ L`
everywhere (`L > 0`) is `L`-smooth. -/
theorem isLSmooth_of_norm_hessianOperator_le {f : E → ℝ} {L : ℝ} (hf2 : ContDiff ℝ 2 f)
    (hL : 0 < L) (hH : ∀ y : E, ‖TauCeti.hessianOperator f y‖ ≤ L) : IsLSmooth f L := by
  rw [isLSmooth_iff_lipschitz]
  refine ⟨hL, hf2.differentiable (by norm_num), fun x y ↦ ?_⟩
  have hgrad_diff : Differentiable ℝ (gradient f) :=
    (contDiff_gradient hf2).differentiable one_ne_zero
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hgrad_diff z) (fun z _ ↦ ?_) (mem_univ y) (mem_univ x)
  rw [TauCeti.fderiv_gradient]
  exact hH z

/-- Whenever `f` is both CNSC with modulus `m` on a nontrivial subspace `Φ ≠ ⊥` and `L`-smooth,
one necessarily has `m ≤ L`. -/
theorem IsCnsc.le_of_isLSmooth {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection]
    {m L : ℝ} (hm : IsCnsc f Φ m) (hL : IsLSmooth f L) (hΦ : Φ ≠ ⊥) : m ≤ L := by
  obtain ⟨v, hv, hv0⟩ := Φ.exists_mem_ne_zero_of_ne_bot hΦ
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hlow := hm.inner_hessian_ge_of_mem 0 hv
  have hupp : ⟪v, TauCeti.hessianOperator f 0 v⟫_ℝ ≤ L * ‖v‖ ^ 2 := by
    calc
      ⟪v, TauCeti.hessianOperator f 0 v⟫_ℝ
          ≤ ‖v‖ * ‖TauCeti.hessianOperator f 0 v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖TauCeti.hessianOperator f 0‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((TauCeti.hessianOperator f 0).le_opNorm v) hv_norm.le
      _ ≤ ‖v‖ * (L * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hL.norm_hessianOperator_le hm.contDiff 0) hv_norm.le)
          hv_norm.le
      _ = L * ‖v‖ ^ 2 := by ring
  nlinarith [sq_pos_of_pos hv_norm]

end Definitions

/-! ### 2. Directional Second-Order Taylor Formula, PL Inequality, and GD Linear Rate -/

section TaylorPLLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Directional Second-Order Taylor Formula** on a real Hilbert space: for any `C²` functional
`f : E → ℝ` and `x, y : E`, `f y - f x - ⟪gradient f x, y - x⟫_ℝ` equals
`∫ t in (0 : ℝ)..1, (1 - t) * ⟪y - x, TauCeti.hessianOperator f (x + t • (y - x)) (y - x)⟫_ℝ`.
-/
theorem directional_second_order_taylor {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) (x y : E) :
    f y - f x - ⟪gradient f x, y - x⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * ⟪y - x, TauCeti.hessianOperator f (x + t • (y - x)) (y - x)⟫_ℝ := by
  set h : E := y - x
  have hdiff : Differentiable ℝ f := hf2.differentiable (by norm_num)
  let F : ℝ → ℝ := fun t ↦ f (x + t • h) + (1 - t) * ⟪h, gradient f (x + t • h)⟫_ℝ
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F ((1 - t) * ⟪h, TauCeti.hessianOperator f (x + t • h) h⟫_ℝ) t := by
    intro t
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hf_t : HasDerivAt (fun s : ℝ ↦ f (x + s • h))
        ⟪gradient f (x + t • h), h⟫_ℝ t := by
      simpa [Function.comp_def, innerSL_apply_apply] using
        (hdiff (x + t • h)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hpath
    have hg_t : HasDerivAt (fun s : ℝ ↦ gradient f (x + s • h))
        (TauCeti.hessianOperator f (x + t • h) h) t := by
      simpa [Function.comp_def] using
        hf2.contDiffAt.hasFDerivAt_gradient.comp_hasDerivAt t hpath
    have hinner_t : HasDerivAt (fun s : ℝ ↦ ⟪h, gradient f (x + s • h)⟫_ℝ)
        ⟪h, TauCeti.hessianOperator f (x + t • h) h⟫_ℝ t := by
      simpa [Function.comp_def, innerSL_apply_apply] using
        (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt t hg_t
    have h1sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hsum := hf_t.fun_add (h1sub.fun_mul hinner_t)
    convert hsum using 1
    rw [real_inner_comm (gradient f (x + t • h)) h]
    ring
  have hcont_H : Continuous (TauCeti.hessianOperator f) :=
    (hf2.contDiff_hessianOperator (m := 0) (by simp)).continuous
  have hcont_integrand :
      Continuous (fun t : ℝ ↦ (1 - t) * ⟪h, TauCeti.hessianOperator f (x + t • h) h⟫_ℝ) := by
    refine (continuous_const.sub continuous_id).mul (continuous_const.inner ?_)
    exact (hcont_H.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hF_deriv t) (hcont_integrand.intervalIntegrable 0 1)
  rw [hint]
  simp only [F, sub_self, zero_mul, add_zero, one_smul, sub_zero, zero_smul, one_mul, h]
  rw [real_inner_comm (y - x) (gradient f x), add_sub_cancel]
  ring

/-- **Subspace Quadratic Lower Bound**: if `IsCnsc f Φ m`, then for all `x, y : E`,
`f x + ⟪gradient f x, y - x⟫_ℝ + (m / 2) * ‖Φ.starProjection (y - x)‖ ^ 2 ≤ f y`. -/
theorem IsCnsc.sub_ge_inner_add_half_norm_sq {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m : ℝ} (hf : IsCnsc f Φ m) (x y : E) :
    f x + ⟪gradient f x, y - x⟫_ℝ + m / 2 * ‖Φ.starProjection (y - x)‖ ^ 2 ≤ f y := by
  set h : E := y - x
  have htaylor := directional_second_order_taylor hf.contDiff x y
  let c : ℝ := m * ‖Φ.starProjection h‖ ^ 2
  have hmono : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * c ≤ (1 - t) * ⟪h, TauCeti.hessianOperator f (x + t • h) h⟫_ℝ := fun t ht ↦
    mul_le_mul_of_nonneg_left (hf.inner_hessian_ge_starProjection (x + t • h) h)
      (sub_nonneg.mpr ht.2)
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * c) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hcont_H : Continuous (TauCeti.hessianOperator f) :=
    (hf.contDiff.contDiff_hessianOperator (m := 0) (by simp)).continuous
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * ⟪h, TauCeti.hessianOperator f (x + t • h) h⟫_ℝ)
      MeasureTheory.volume 0 1 := by
    refine ((continuous_const.sub continuous_id).mul
      (continuous_const.inner ?_)).intervalIntegrable 0 1
    exact (hcont_H.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hint_le := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hmono
  have hint_val : (∫ t in (0 : ℝ)..1, (1 - t) * c) = m / 2 * ‖Φ.starProjection h‖ ^ 2 := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (-(1 - s) ^ 2 / 2) * c) ((1 - t) * c) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 := ((h1.fun_pow 2).neg.div_const 2).mul_const c
      convert h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_lhs]
    simp [c]
    ring
  linarith

/-- Every CNSC objective (`m ≥ 0`) is globally convex on `E`. -/
theorem IsCnsc.convexOn {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection]
    {m : ℝ} (hf : IsCnsc f Φ m) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x₁ _ x₂ _ a b ha hb hab
  let xMid : E := a • x₁ + b • x₂
  have hsup : ∀ z : E, f xMid + ⟪gradient f xMid, z - xMid⟫_ℝ ≤ f z := fun z ↦ by
    have hsub := hf.sub_ge_inner_add_half_norm_sq xMid z
    have hquad : 0 ≤ m / 2 * ‖Φ.starProjection (z - xMid)‖ ^ 2 :=
      mul_nonneg (div_nonneg hf.nonneg zero_le_two) (sq_nonneg _)
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hsup x₁) ha
  have h2 := mul_le_mul_of_nonneg_left (hsup x₂) hb
  have hcomb :
      a * (f xMid + ⟪gradient f xMid, x₁ - xMid⟫_ℝ) +
        b * (f xMid + ⟪gradient f xMid, x₂ - xMid⟫_ℝ) = f xMid := by
    have hlin : a * ⟪gradient f xMid, x₁ - xMid⟫_ℝ + b * ⟪gradient f xMid, x₂ - xMid⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have hvec : a • (x₁ - xMid) + b • (x₂ - xMid) = 0 := by
        calc
          a • (x₁ - xMid) + b • (x₂ - xMid)
              = (a • x₁ + b • x₂) - (a + b) • xMid := by
                simp only [smul_sub, add_smul]; module
          _ = xMid - (1 : ℝ) • xMid := by rw [hab]
          _ = 0 := by simp [xMid]
      rw [hvec, inner_zero_right]
    calc
      a * (f xMid + ⟪gradient f xMid, x₁ - xMid⟫_ℝ) +
          b * (f xMid + ⟪gradient f xMid, x₂ - xMid⟫_ℝ)
          = (a + b) * f xMid +
              (a * ⟪gradient f xMid, x₁ - xMid⟫_ℝ + b * ⟪gradient f xMid, x₂ - xMid⟫_ℝ) := by
            ring
      _ = f xMid := by rw [hab, hlin, one_mul, add_zero]
  simpa only [smul_eq_mul] using hcomb ▸ add_le_add h1 h2

/-- For strictly positive modulus `0 < m` on a closed subspace `Φ` (`[CompleteSpace Φ]`), `f`
attains its global minimum on `E` at a unique point `zStar ∈ Φ`. -/
theorem IsCnsc.existsUnique_projected_isMinOn {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] [CompleteSpace Φ] {m : ℝ} (hf : IsCnsc f Φ m) (hm : 0 < m) :
    ∃! zStar : E, zStar ∈ Φ ∧ IsMinOn f Set.univ zStar := by
  let g : Φ → ℝ := fun v ↦ f (v : E)
  have hlow_quad : ∀ v : Φ, f 0 - ‖gradient f 0‖ ^ 2 / (2 * m) ≤ g v := by
    intro v
    have hsub := hf.sub_ge_inner_add_half_norm_sq 0 (v : E)
    have hproj : Φ.starProjection ((v : E) - 0) = (v : E) := by
      rw [sub_zero, Φ.starProjection_eq_self_iff.mpr v.2]
    have hcs : -‖gradient f 0‖ * ‖(v : E)‖ ≤ ⟪gradient f 0, (v : E)⟫_ℝ := by
      have habs := abs_real_inner_le_norm (gradient f 0) (v : E)
      linarith [(abs_le.mp habs).1]
    have hsq : 0 ≤ (m * ‖(v : E)‖ - ‖gradient f 0‖) ^ 2 := sq_nonneg _
    have halg : -(‖gradient f 0‖ ^ 2 / (2 * m)) ≤
        -‖gradient f 0‖ * ‖(v : E)‖ + m / 2 * ‖(v : E)‖ ^ 2 := by
      have hm2 : 0 < 2 * m := by positivity
      rw [← neg_div, div_le_iff₀ hm2]
      nlinarith
    simp only [sub_zero] at hproj hsub
    rw [hproj] at hsub
    linarith
  have hbdd : BddBelow (Set.range g) := ⟨f 0 - ‖gradient f 0‖ ^ 2 / (2 * m), by
    rintro _ ⟨v, rfl⟩; exact hlow_quad v⟩
  set fStar : ℝ := iInf g
  have hex_seq : ∀ n : ℕ, ∃ v : Φ, g v < fStar + 1 / (n + 1 : ℝ) := fun n ↦
    exists_lt_of_ciInf_lt (lt_add_of_pos_right fStar (by positivity))
  let u : ℕ → Φ := fun n ↦ Classical.choose (hex_seq n)
  have hu_spec : ∀ n : ℕ, fStar ≤ g (u n) ∧ g (u n) < fStar + 1 / (n + 1 : ℝ) := fun n ↦
    ⟨ciInf_le hbdd (u n), Classical.choose_spec (hex_seq n)⟩
  have hu_lim : Tendsto (fun n ↦ g (u n)) atTop (𝓝 fStar) := by
    have hupper : Tendsto (fun n : ℕ ↦ fStar + 1 / (n + 1 : ℝ)) atTop (𝓝 (fStar + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hupper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ (hu_spec n).1) (fun n ↦ (hu_spec n).2.le)
  have hmid : ∀ j k : ℕ,
      m / 8 * ‖u j - u k‖ ^ 2 ≤ 1 / 2 * (g (u j) - fStar) + 1 / 2 * (g (u k) - fStar) := by
    intro j k
    let w : Φ := (1 / 2 : ℝ) • (u j + u k)
    have hj := hf.sub_ge_inner_add_half_norm_sq (w : E) (u j : E)
    have hk := hf.sub_ge_inner_add_half_norm_sq (w : E) (u k : E)
    have hw_min : fStar ≤ g w := ciInf_le hbdd w
    have hdiff_j : (u j : E) - (w : E) = (1 / 2 : ℝ) • ((u j : E) - (u k : E)) := by
      simp only [w, Submodule.coe_smul, Submodule.coe_add]
      module
    have hdiff_k : (u k : E) - (w : E) = -(1 / 2 : ℝ) • ((u j : E) - (u k : E)) := by
      simp only [w, Submodule.coe_smul, Submodule.coe_add]
      module
    have hproj_jk : Φ.starProjection ((u j : E) - (u k : E)) = (u j : E) - (u k : E) :=
      Φ.starProjection_eq_self_iff.mpr (Φ.sub_mem (u j).2 (u k).2)
    have hnorm_j : ‖Φ.starProjection ((u j : E) - (w : E))‖ = 1 / 2 * ‖u j - u k‖ := by
      rw [hdiff_j, map_smul, hproj_jk, norm_smul, Real.norm_of_nonneg (by norm_num)]
      rfl
    have hnorm_k : ‖Φ.starProjection ((u k : E) - (w : E))‖ = 1 / 2 * ‖u j - u k‖ := by
      rw [hdiff_k, map_smul, hproj_jk, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
      rfl
    have hinner_zero :
        ⟪gradient f (w : E), (u j : E) - (w : E)⟫_ℝ +
          ⟪gradient f (w : E), (u k : E) - (w : E)⟫_ℝ = 0 := by
      rw [← inner_add_right, hdiff_j, hdiff_k]
      have hvec : (1 / 2 : ℝ) • ((u j : E) - (u k : E)) +
          -(1 / 2 : ℝ) • ((u j : E) - (u k : E)) = 0 := by module
      rw [hvec, inner_zero_right]
    rw [hnorm_j] at hj
    rw [hnorm_k] at hk
    have hj' : g w + ⟪gradient f (w : E), (u j : E) - (w : E)⟫_ℝ +
        m / 8 * ‖u j - u k‖ ^ 2 ≤ g (u j) := by
      convert hj using 1
      ring
    have hk' : g w + ⟪gradient f (w : E), (u k : E) - (w : E)⟫_ℝ +
        m / 8 * ‖u j - u k‖ ^ 2 ≤ g (u k) := by
      convert hk using 1
      ring
    linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < m / 8 * ε ^ 2 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim (m / 8 * ε ^ 2) hε'
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hj_dist : |g (u j) - fStar| < m / 8 * ε ^ 2 := hN j hj
    have hk_dist : |g (u k) - fStar| < m / 8 * ε ^ 2 := hN k hk
    have hle := hmid j k
    have hsq : m / 8 * ‖u j - u k‖ ^ 2 < m / 8 * ε ^ 2 := by
      linarith [(abs_lt.mp hj_dist).2, (abs_lt.mp hk_dist).2]
    have hnorm_sq : ‖u j - u k‖ ^ 2 < ε ^ 2 := (mul_lt_mul_iff_right₀ (by positivity)).mp hsq
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_sq
  obtain ⟨zΦ, hzΦ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg_cont : Continuous g := hf.contDiff.continuous.comp continuous_subtype_val
  have hg_val : g zΦ = fStar :=
    tendsto_nhds_unique (hg_cont.continuousAt.tendsto.comp hzΦ) hu_lim
  have hz_min : IsMinOn f Set.univ (zΦ : E) := by
    intro y _
    change f (zΦ : E) ≤ f y
    change g zΦ ≤ f y
    have hproj : fStar ≤ f (Φ.starProjection y) :=
      ciInf_le hbdd ⟨Φ.starProjection y, Φ.starProjection_apply_mem y⟩
    rw [← hf.isSubspaceFactored y] at hproj
    exact hg_val ▸ hproj
  refine ⟨(zΦ : E), ⟨zΦ.2, hz_min⟩, fun z' ⟨hz'Φ, hz'_min⟩ ↦ ?_⟩
  have hsub := hf.sub_ge_inner_add_half_norm_sq (zΦ : E) z'
  have hgrad0 : gradient f (zΦ : E) = 0 := gradient_eq_zero_of_isMinOn hf.differentiable hz_min
  have hproj_eq : Φ.starProjection (z' - (zΦ : E)) = z' - (zΦ : E) :=
    Φ.starProjection_eq_self_iff.mpr (Φ.sub_mem hz'Φ zΦ.2)
  have hfz : f z' ≤ f (zΦ : E) := hz'_min (mem_univ _)
  rw [hgrad0, inner_zero_left, add_zero, hproj_eq] at hsub
  have hnorm0 : ‖z' - (zΦ : E)‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- Characterization of global minimizers of a CNSC objective (`0 < m`): `y : E` is a global
minimizer of `f` if and only if `Φ.starProjection y` equals the unique projected minimizer. -/
theorem IsCnsc.isMinOn_iff_starProjection_eq {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m : ℝ} (hf : IsCnsc f Φ m) (hm : 0 < m)
    {zStar : E} (hzΦ : zStar ∈ Φ) (hzMin : IsMinOn f Set.univ zStar) (y : E) :
    IsMinOn f Set.univ y ↔ Φ.starProjection y = zStar := by
  refine ⟨fun hyMin ↦ ?_, fun hproj y' hy' ↦ ?_⟩
  · have hsub := hf.sub_ge_inner_add_half_norm_sq zStar (Φ.starProjection y)
    have hgrad0 : gradient f zStar = 0 := gradient_eq_zero_of_isMinOn hf.differentiable hzMin
    have hproj_diff :
        Φ.starProjection (Φ.starProjection y - zStar) = Φ.starProjection y - zStar :=
      Φ.starProjection_eq_self_iff.mpr (Φ.sub_mem (Φ.starProjection_apply_mem y) hzΦ)
    rw [hgrad0, inner_zero_left, add_zero, hproj_diff, ← hf.isSubspaceFactored y] at hsub
    have hle : f y ≤ f zStar := hyMin (mem_univ zStar)
    have hnorm0 : ‖Φ.starProjection y - zStar‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))
  · rw [hf.isSubspaceFactored y, hproj]
    exact hzMin hy'

/-- Global quadratic growth and **Polyak–Łojasiewicz (PL) inequality** for CNSC (`0 < m`):
for every `y : E` and any global minimizer `yStar` of `f`,
`(m / 2) * ‖Φ.starProjection (y - yStar)‖ ^ 2 ≤ f y - f yStar` and
`f y - f yStar ≤ (1 / (2 * m)) * ‖gradient f y‖ ^ 2`. -/
theorem IsCnsc.sub_le_inv_two_mul_norm_grad_sq {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m : ℝ} (hf : IsCnsc f Φ m) (hm : 0 < m)
    {yStar : E} (hyMin : IsMinOn f Set.univ yStar) (y : E) :
    m / 2 * ‖Φ.starProjection (y - yStar)‖ ^ 2 ≤ f y - f yStar ∧
      f y - f yStar ≤ 1 / (2 * m) * ‖gradient f y‖ ^ 2 := by
  have hgrad_min : gradient f yStar = 0 := gradient_eq_zero_of_isMinOn hf.differentiable hyMin
  have hlow := hf.sub_ge_inner_add_half_norm_sq yStar y
  rw [hgrad_min, inner_zero_left, add_zero] at hlow
  refine ⟨by linarith, ?_⟩
  have hupp := hf.sub_ge_inner_add_half_norm_sq y yStar
  set d : E := Φ.starProjection (yStar - y)
  have hgrad_mem : gradient f y ∈ Φ := hf.gradient_mem y
  have hinner_eq : ⟪gradient f y, yStar - y⟫_ℝ = ⟪gradient f y, d⟫_ℝ := by
    have horth : (yStar - y) - d ∈ Φᗮ := Φ.sub_starProjection_mem_orthogonal (yStar - y)
    have h0 : ⟪gradient f y, (yStar - y) - d⟫_ℝ = 0 :=
      (Φ.mem_orthogonal _).mp horth (gradient f y) hgrad_mem
    rw [inner_sub_right] at h0
    linarith
  have hcomplete : 0 ≤ m / 2 * ‖d + (1 / m) • gradient f y‖ ^ 2 :=
    mul_nonneg (div_nonneg hm.le zero_le_two) (sq_nonneg _)
  have hexpand : m / 2 * ‖d + (1 / m) • gradient f y‖ ^ 2 =
      ⟪gradient f y, d⟫_ℝ + m / 2 * ‖d‖ ^ 2 + 1 / (2 * m) * ‖gradient f y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hm.le),
      real_inner_smul_right, real_inner_comm d (gradient f y)]
    have hm0 : m ≠ 0 := hm.ne'
    field_simp [hm0]
    ring
  rw [hinner_eq] at hupp
  linarith

/-- Global Polyak–Łojasiewicz inequality `2 * m * (f y - f yStar) ≤ ‖gradient f y‖ ^ 2` for CNSC
(`0 < m`). -/
theorem IsCnsc.pl_ineq {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection]
    {m : ℝ} (hf : IsCnsc f Φ m) (hm : 0 < m)
    {yStar : E} (hyMin : IsMinOn f Set.univ yStar) (y : E) :
    2 * m * (f y - f yStar) ≤ ‖gradient f y‖ ^ 2 := by
  have h := (hf.sub_le_inv_two_mul_norm_grad_sq hm hyMin y).2
  have hm2 : 0 < 2 * m := by positivity
  rw [one_div_mul_eq_div, le_div_iff₀ hm2] at h
  linarith

/-- Bridge from `Optimization.IsCnsc` (`0 < m`) at a global minimizer `yStar` to
`TauCeti.IsPolyakLojasiewicz m (f yStar) f (gradient f)`. -/
theorem IsCnsc.isPolyakLojasiewicz {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection]
    {m : ℝ} (hf : IsCnsc f Φ m) (hm : 0 < m)
    {yStar : E} (hyMin : IsMinOn f Set.univ yStar) :
    TauCeti.IsPolyakLojasiewicz m (f yStar) f (gradient f) :=
  ⟨hm, fun y ↦ ⟨hyMin (mem_univ y), hf.pl_ineq hm hyMin y⟩⟩

/-- Constant-step gradient descent iteration `y_{k+1} = y_k - η • ∇f(y_k)`. -/
def constStepGdIter (f : E → ℝ) (η : ℝ) (y₀ : E) : ℕ → E :=
  Nat.rec y₀ (fun _ yk ↦ yk - η • gradient f yk)

/-- Definitional unfolding of `Optimization.constStepGdIter`. -/
theorem constStepGdIter_def (f : E → ℝ) (η : ℝ) (y₀ : E) :
    constStepGdIter f η y₀ = Nat.rec y₀ (fun _ yk ↦ yk - η • gradient f yk) := rfl

@[simp, grind =]
theorem constStepGdIter_zero (f : E → ℝ) (η : ℝ) (y₀ : E) :
    constStepGdIter f η y₀ 0 = y₀ := rfl

@[simp, grind =]
theorem constStepGdIter_succ (f : E → ℝ) (η : ℝ) (y₀ : E) (k : ℕ) :
    constStepGdIter f η y₀ (k + 1) =
      constStepGdIter f η y₀ k - η • gradient f (constStepGdIter f η y₀ k) := rfl

/-- Correspondence between `Optimization.constStepGdIter` and function iteration `^[k]`. -/
theorem constStepGdIter_eq_iterate (f : E → ℝ) (η : ℝ) (y₀ : E) (k : ℕ) :
    constStepGdIter f η y₀ k = (fun u ↦ u - η • gradient f u)^[k] y₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [constStepGdIter_succ, Function.iterate_succ_apply', ih]

/-- Nullspace invariance of gradient descent under CNSC:
`Φᗮ.starProjection (constStepGdIter f η y₀ k)` is invariant along the entire trajectory. -/
theorem IsCnsc.starProjection_orthogonal_constStepGdIter {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m : ℝ} (hf : IsCnsc f Φ m) (η : ℝ) (y₀ : E) (k : ℕ) :
    Φᗮ.starProjection (constStepGdIter f η y₀ k) = Φᗮ.starProjection y₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [constStepGdIter_succ, map_sub, map_smul,
      Φ.starProjection_orthogonal_apply_eq_zero (hf.gradient_mem _), smul_zero, sub_zero, ih]

/-- One-step geometric contraction of constant-step gradient descent (`0 ≤ η ≤ 2 / L`) under
CNSC (`0 < m`) and `L`-smoothness without full-space strong convexity. -/
theorem IsCnsc.constStepGdIter_sub_isMinOn_step {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m L : ℝ} (hf : IsCnsc f Φ m) (hm : 0 < m)
    (hL : IsLSmooth f L) {yStar : E} (hyMin : IsMinOn f Set.univ yStar)
    {η : ℝ} (hη0 : 0 ≤ η) (hηL : η ≤ 2 / L) (y₀ : E) (k : ℕ) :
    f (constStepGdIter f η y₀ (k + 1)) - f yStar ≤
      (1 - 2 * m * η * (1 - L * η / 2)) * (f (constStepGdIter f η y₀ k) - f yStar) := by
  set yk := constStepGdIter f η y₀ k
  have hdesc := hL.apply_le_add_inner_add_div_norm_sq yk (yk - η • gradient f yk)
  have hsub_eq : (yk - η • gradient f yk) - yk = -η • gradient f yk := by module
  rw [hsub_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, norm_neg, Real.norm_of_nonneg hη0] at hdesc
  have hstep_grad : f (yk - η • gradient f yk) - f yStar ≤
      (f yk - f yStar) - η * (1 - L * η / 2) * ‖gradient f yk‖ ^ 2 := by
    linarith [show -η * ‖gradient f yk‖ ^ 2 + L / 2 * (η * ‖gradient f yk‖) ^ 2 =
      -(η * (1 - L * η / 2) * ‖gradient f yk‖ ^ 2) by ring]
  have hcoeff : 0 ≤ η * (1 - L * η / 2) := by
    have h1 : 0 ≤ 1 - L * η / 2 := by
      have hmul : L * η ≤ 2 := (le_div_iff₀' hL.pos).mp hηL
      linarith
    exact mul_nonneg hη0 h1
  have hpl := mul_le_mul_of_nonneg_left (hf.pl_ineq hm hyMin yk) hcoeff
  change f (yk - η • gradient f yk) - f yStar ≤ _
  linarith [show η * (1 - L * η / 2) * (2 * m * (f yk - f yStar)) =
    2 * m * η * (1 - L * η / 2) * (f yk - f yStar) by ring]

/-- Global `(1 - m / L) ^ k` linear convergence rate of gradient descent with canonical stepsize
`η = 1 / L` under CNSC (`0 < m`) and `L`-smoothness, proved via
`TauCeti.sub_le_one_sub_div_pow_mul_of_isPolyakLojasiewicz`. -/
theorem IsCnsc.constStepGdIter_sub_isMinOn_le {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m L : ℝ} (hf : IsCnsc f Φ m) (hm : 0 < m)
    (hL : IsLSmooth f L) {yStar : E} (hyMin : IsMinOn f Set.univ yStar) (y₀ : E) (k : ℕ) :
    f (constStepGdIter f (1 / L) y₀ k) - f yStar ≤ (1 - m / L) ^ k * (f y₀ - f yStar) := by
  rw [constStepGdIter_eq_iterate]
  exact (TauCeti.sub_le_one_sub_div_pow_mul_of_isPolyakLojasiewicz hL.pos
    hL.apply_le_add_inner_add_div_norm_sq (hf.isPolyakLojasiewicz hm hyMin) y₀ k).2

/-- Subspace iterate distance convergence bound
`‖Φ.starProjection (constStepGdIter f (1 / L) y₀ k - yStar)‖ ^ 2 ≤
(2 / m) * (1 - m / L) ^ k * (f y₀ - f yStar)`. -/
theorem IsCnsc.norm_starProjection_constStepGdIter_sub_sq_le {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] {m L : ℝ} (hf : IsCnsc f Φ m) (hm : 0 < m)
    (hL : IsLSmooth f L) {yStar : E} (hyMin : IsMinOn f Set.univ yStar) (y₀ : E) (k : ℕ) :
    ‖Φ.starProjection (constStepGdIter f (1 / L) y₀ k - yStar)‖ ^ 2 ≤
      2 / m * (1 - m / L) ^ k * (f y₀ - f yStar) := by
  have hlow := (hf.sub_le_inv_two_mul_norm_grad_sq hm hyMin (constStepGdIter f (1 / L) y₀ k)).1
  have hobj := hf.constStepGdIter_sub_isMinOn_le hm hL hyMin y₀ k
  have hm0 : m ≠ 0 := hm.ne'
  calc
    ‖Φ.starProjection (constStepGdIter f (1 / L) y₀ k - yStar)‖ ^ 2
        = 2 / m * (m / 2 * ‖Φ.starProjection (constStepGdIter f (1 / L) y₀ k - yStar)‖ ^ 2) := by
          field_simp [hm0]
    _ ≤ 2 / m * ((1 - m / L) ^ k * (f y₀ - f yStar)) :=
      mul_le_mul_of_nonneg_left (hlow.trans hobj) (by positivity)
    _ = 2 / m * (1 - m / L) ^ k * (f y₀ - f yStar) := by ring

end TaylorPLLinear

/-! ### 3. Concrete $\mathbb{R}^4$ Rank-2 CNSC Witness and Full-Space Separation -/

section Rank2Witness

private def rank2Subspace : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
    EuclideanSpace.single (1 : Fin 4) (1 : ℝ)}

private lemma mem_rank2Subspace_iff (v : EuclideanSpace ℝ (Fin 4)) :
    v ∈ rank2Subspace ↔ v 2 = 0 ∧ v 3 = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  rw [rank2Subspace, Submodule.mem_span_pair]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨?_, ?_⟩, fun ⟨h2, h3⟩ ↦ ⟨v 0, v 1, ?_⟩⟩
  · have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 2) hab
    simpa [e₀, e₁] using h.symm
  · have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3) hab
    simpa [e₀, e₁] using h.symm
  · ext i
    fin_cases i <;> simp [h2, h3]

private lemma starProjection_rank2Subspace (y : EuclideanSpace ℝ (Fin 4)) :
    rank2Subspace.starProjection y =
      (y 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
        (y 1) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
  let p : EuclideanSpace ℝ (Fin 4) :=
    (y 0) • EuclideanSpace.single 0 1 + (y 1) • EuclideanSpace.single 1 1
  have hp_mem : p ∈ rank2Subspace := (mem_rank2Subspace_iff p).mpr ⟨by simp [p], by simp [p]⟩
  have hdiff_orth : ∀ w ∈ rank2Subspace, ⟪y - p, w⟫_ℝ = 0 := fun w hw ↦ by
    obtain ⟨hw2, hw3⟩ := (mem_rank2Subspace_iff w).mp hw
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, p,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    simp [hw2, hw3]
  have hp_eq := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem hdiff_orth
  dsimp only [p] at hp_eq
  exact hp_eq

private def rank2WitnessObj (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (y 0) ^ 2 + (5 / 2 : ℝ) * (y 1) ^ 2 + Real.sqrt (1 + (y 0) ^ 2) - 1

private lemma contDiff_rank2WitnessObj : ContDiff ℝ 2 rank2WitnessObj := by
  let c0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 0
  let c1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 1
  have hsqrt : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.sqrt (1 + (c0 y) ^ 2)) :=
    (contDiff_const.add (c0.contDiff.pow 2)).sqrt fun y ↦ by positivity
  have heq : rank2WitnessObj = fun y ↦
      (c0 y) ^ 2 + (5 / 2 : ℝ) * (c1 y) ^ 2 + Real.sqrt (1 + (c0 y) ^ 2) - 1 := rfl
  rw [heq]
  exact (((c0.contDiff.pow 2).add ((c1.contDiff.pow 2).const_smul (5 / 2 : ℝ))).add
    hsqrt).sub contDiff_const

private lemma rank2WitnessObj_nonneg (y : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ rank2WitnessObj y := by
  have h1 : 1 ≤ Real.sqrt (1 + (y 0) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (y 0)])
  have h0 : 0 ≤ (y 0) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (5 / 2 : ℝ) * (y 1) ^ 2 := by positivity
  dsimp only [rank2WitnessObj]
  linarith

private lemma rank2WitnessObj_eq_zero_iff (y : EuclideanSpace ℝ (Fin 4)) :
    rank2WitnessObj y = 0 ↔ y ∈ rank2Subspaceᗮ := by
  have horth : y ∈ rank2Subspaceᗮ ↔ y 0 = 0 ∧ y 1 = 0 := by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ w hw ↦ ?_⟩
    · have := h (EuclideanSpace.single 0 1) ((mem_rank2Subspace_iff _).mpr ⟨by simp, by simp⟩)
      simpa [EuclideanSpace.inner_single_left] using this
    · have := h (EuclideanSpace.single 1 1) ((mem_rank2Subspace_iff _).mpr ⟨by simp, by simp⟩)
      simpa [EuclideanSpace.inner_single_left] using this
    · obtain ⟨hw2, hw3⟩ := (mem_rank2Subspace_iff w).mp hw
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
        h0, h1, hw2, hw3, mul_zero, zero_mul, add_zero]
  rw [horth]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [rank2WitnessObj, h0, h1]⟩
  dsimp only [rank2WitnessObj] at h
  have hsqrt1 : 1 ≤ Real.sqrt (1 + (y 0) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (y 0)])
  have hy0_sq : (y 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), h, hsqrt1]
  have hy1_sq : (y 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), h, hsqrt1]
  exact ⟨sq_eq_zero_iff.mp hy0_sq, sq_eq_zero_iff.mp hy1_sq⟩

private lemma hasDerivAt_rank2_line (y v : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rank2WitnessObj (y + s • v))
      ((2 * (y 0 + t * v 0) + (y 0 + t * v 0) / Real.sqrt (1 + (y 0 + t * v 0) ^ 2)) * v 0 +
        5 * (y 1 + t * v 1) * v 1) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ y 0 + s * v 0) (v 0) t := by
    simpa using ((hasDerivAt_id t).mul_const (v 0)).const_add (y 0)
  have hb : HasDerivAt (fun s : ℝ ↦ y 1 + s * v 1) (v 1) t := by
    simpa using ((hasDerivAt_id t).mul_const (v 1)).const_add (y 1)
  have ha2 : HasDerivAt (fun s : ℝ ↦ (y 0 + s * v 0) ^ 2) (2 * (y 0 + t * v 0) * v 0) t := by
    simpa [mul_assoc] using ha.fun_pow 2
  have hb2 : HasDerivAt (fun s : ℝ ↦ (5 / 2 : ℝ) * (y 1 + s * v 1) ^ 2)
      (5 * (y 1 + t * v 1) * v 1) t := by
    have h := (hb.fun_pow 2).const_mul (5 / 2 : ℝ)
    convert h using 1
    ring
  have hrad : HasDerivAt (fun s : ℝ ↦ 1 + (y 0 + s * v 0) ^ 2)
      (2 * (y 0 + t * v 0) * v 0) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ha2
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + (y 0 + s * v 0) ^ 2))
      ((2 * (y 0 + t * v 0) * v 0) / (2 * Real.sqrt (1 + (y 0 + t * v 0) ^ 2))) t :=
    hrad.sqrt (by positivity)
  have htotal := ((ha2.fun_add hb2).fun_add hsqrt).fun_sub (hasDerivAt_const t (1 : ℝ))
  have hfun : (fun s : ℝ ↦ rank2WitnessObj (y + s • v)) = fun s : ℝ ↦
      (y 0 + s * v 0) ^ 2 + (5 / 2 : ℝ) * (y 1 + s * v 1) ^ 2 +
        Real.sqrt (1 + (y 0 + s * v 0) ^ 2) - 1 := by
    ext s
    simp only [rank2WitnessObj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hfun]
  convert htotal using 1
  ring

private lemma gradient_rank2WitnessObj (y : EuclideanSpace ℝ (Fin 4)) :
    gradient rank2WitnessObj y =
      (2 * y 0 + y 0 / Real.sqrt (1 + (y 0) ^ 2)) •
        EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      (5 * y 1) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
  set g : EuclideanSpace ℝ (Fin 4) :=
    (2 * y 0 + y 0 / Real.sqrt (1 + (y 0) ^ 2)) • EuclideanSpace.single 0 1 +
    (5 * y 1) • EuclideanSpace.single 1 1
  have hg_inner : ∀ h : EuclideanSpace ℝ (Fin 4),
      ⟪g, h⟫_ℝ = (2 * y 0 + y 0 / Real.sqrt (1 + (y 0) ^ 2)) * h 0 + 5 * y 1 * h 1 := fun h ↦ by
    simp only [g, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul, mul_assoc]
  have hdiff : DifferentiableAt ℝ rank2WitnessObj y :=
    (contDiff_rank2WitnessObj.differentiable (by norm_num)) y
  refine ext_inner_right ℝ fun v ↦ ?_
  have h1 : HasDerivAt (fun s : ℝ ↦ rank2WitnessObj (y + s • v))
      ⟪gradient rank2WitnessObj y, v⟫_ℝ 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    simpa [Function.comp_def, innerSL_apply_apply] using
      hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h2 := hasDerivAt_rank2_line y v 0
  simp only [zero_mul, add_zero] at h2
  exact (h1.unique h2).trans (hg_inner v).symm

private lemma hessianOperator_rank2WitnessObj (y v : EuclideanSpace ℝ (Fin 4)) :
    ⟪v, TauCeti.hessianOperator rank2WitnessObj y v⟫_ℝ =
      (2 + (1 + (y 0) ^ 2)⁻¹ * (Real.sqrt (1 + (y 0) ^ 2))⁻¹) * (v 0) ^ 2 +
        5 * (v 1) ^ 2 := by
  have hH : HasFDerivAt (gradient rank2WitnessObj)
      (TauCeti.hessianOperator rank2WitnessObj y) y :=
    contDiff_rank2WitnessObj.contDiffAt.hasFDerivAt_gradient
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ ⟪v, gradient rank2WitnessObj (y + t • v)⟫_ℝ)
      ⟪v, TauCeti.hessianOperator rank2WitnessObj y v⟫_ℝ 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ gradient rank2WitnessObj (y + t • v))
        (TauCeti.hessianOperator rank2WitnessObj y v) 0 := by
      simpa [Function.comp_def] using hH.comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hg
  have hfun : (fun t : ℝ ↦ ⟪v, gradient rank2WitnessObj (y + t • v)⟫_ℝ) =
      fun t : ℝ ↦ (2 * (y 0 + t * v 0) +
        (y 0 + t * v 0) / Real.sqrt (1 + (y 0 + t * v 0) ^ 2)) * v 0 +
        5 * (y 1 + t * v 1) * v 1 := by
    ext t
    rw [gradient_rank2WitnessObj (y + t • v)]
    simp only [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hfun] at hderiv1
  have ha : HasDerivAt (fun t : ℝ ↦ y 0 + t * v 0) (v 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (y 0)
  have hb : HasDerivAt (fun t : ℝ ↦ y 1 + t * v 1) (v 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (y 1)
  have ha2 : HasDerivAt (fun t : ℝ ↦ (y 0 + t * v 0) ^ 2) (2 * y 0 * v 0) 0 := by
    simpa [mul_assoc] using ha.fun_pow 2
  have hrad : HasDerivAt (fun t : ℝ ↦ 1 + (y 0 + t * v 0) ^ 2) (2 * y 0 * v 0) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ha2
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + (y 0 + t * v 0) ^ 2))
      ((2 * y 0 * v 0) / (2 * Real.sqrt (1 + (y 0) ^ 2))) 0 := by
    simpa using hrad.sqrt (by positivity)
  have hdiv_raw := ha.fun_div hsqrt (by positivity)
  simp only [zero_mul, add_zero] at hdiv_raw
  have hdiv : HasDerivAt
      (fun t : ℝ ↦ (y 0 + t * v 0) / Real.sqrt (1 + (y 0 + t * v 0) ^ 2))
      ((v 0 * Real.sqrt (1 + (y 0) ^ 2) -
        y 0 * ((2 * y 0 * v 0) / (2 * Real.sqrt (1 + (y 0) ^ 2)))) /
        (Real.sqrt (1 + (y 0) ^ 2)) ^ 2) 0 := hdiv_raw
  have hterm0 := ((ha.const_mul 2).fun_add hdiv).mul_const (v 0)
  have hterm1 := (hb.const_mul 5).mul_const (v 1)
  have hderiv2 := hterm0.fun_add hterm1
  rw [hderiv1.unique hderiv2]
  have hs_pos : 0 < Real.sqrt (1 + (y 0) ^ 2) := by positivity
  have hs_sq : (Real.sqrt (1 + (y 0) ^ 2)) ^ 2 = 1 + (y 0) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs_pow3 : (Real.sqrt (1 + (y 0) ^ 2)) ^ 3 =
      (1 + (y 0) ^ 2) * Real.sqrt (1 + (y 0) ^ 2) := by
    rw [pow_succ, hs_sq]
  field_simp [hs_pos.ne']
  rw [hs_pow3, hs_sq]
  ring

/-- **Concrete `EuclideanSpace ℝ (Fin 4)` Rank-2 CNSC Witness**:
For the proper nontrivial 2D subspace `Φ = span{e₀, e₁} ⊆ ℝ^4` (`Φ ≠ ⊥`, `Φ ≠ ⊤`) and the
non-quadratic smooth potential `f y = y_0^2 + (5/2) y_1^2 + √(1 + y_0^2) - 1`:
1. `f` is CNSC on `Φ` with modulus `m = 2 > 0` (`Optimization.IsCnsc f Φ 2`), `5`-smooth
   (`Optimization.IsLSmooth f 5`), and satisfies `TauCeti.IsPolyakLojasiewicz 2 0 f (gradient f)`;
2. `f` fails full-space `μ`-strong convexity on `ℝ^4` for every `μ > 0` and has global minimizer
   plane `Φᗮ` (with minimum value `0`);
3. From `y₀ = ![1, 1, 2, -3]`, GD with `η = 1 / 5` satisfies
   `f (constStepGdIter f (1 / 5) y₀ k) ≤ (3 / 5) ^ k * f y₀` and preserves
   `(y_k 2, y_k 3) = (2, -3)` for every `k : ℕ`. -/
theorem exists_fin4_rank2_cnsc_witness :
    ∃ (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (f : EuclideanSpace ℝ (Fin 4) → ℝ),
      Φ = Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ)} ∧
      Φ ≠ ⊥ ∧ Φ ≠ ⊤ ∧
      f = (fun y ↦ (y 0) ^ 2 + (5 / 2 : ℝ) * (y 1) ^ 2 + Real.sqrt (1 + (y 0) ^ 2) - 1) ∧
      IsCnsc f Φ 2 ∧
      IsLSmooth f 5 ∧
      TauCeti.IsPolyakLojasiewicz 2 0 f (gradient f) ∧
      (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ f) ∧
      (∀ y : EuclideanSpace ℝ (Fin 4), IsMinOn f Set.univ y ↔ y ∈ Φᗮ) ∧
      (∀ y : EuclideanSpace ℝ (Fin 4), 4 * f y ≤ ‖gradient f y‖ ^ 2) ∧
      (let y₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 2, -3]
       ∀ k : ℕ, f (constStepGdIter f (1 / 5) y₀ k) ≤ (3 / 5 : ℝ) ^ k * f y₀ ∧
         constStepGdIter f (1 / 5) y₀ k 2 = 2 ∧
         constStepGdIter f (1 / 5) y₀ k 3 = -3) := by
  have hne_bot : rank2Subspace ≠ ⊥ := by
    intro hbot
    have hmem : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ rank2Subspace :=
      (mem_rank2Subspace_iff _).mpr ⟨by simp, by simp⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) hmem
    simp at h0
  have hne_top : rank2Subspace ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ rank2Subspace :=
      htop ▸ Submodule.mem_top
    obtain ⟨h2, _⟩ := (mem_rank2Subspace_iff _).mp hmem
    simp at h2
  have hsf : IsSubspaceFactored rank2WitnessObj rank2Subspace := by
    intro y
    dsimp only [rank2WitnessObj]
    rw [starProjection_rank2Subspace]
    simp
  have hcnsc : IsCnsc rank2WitnessObj rank2Subspace 2 := by
    refine ⟨by norm_num, contDiff_rank2WitnessObj, hsf, fun y v hv ↦ ?_⟩
    obtain ⟨hv2, hv3⟩ := (mem_rank2Subspace_iff v).mp hv
    rw [hessianOperator_rank2WitnessObj y v]
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hv2, hv3]
    have hpos : 0 < (1 + (y 0) ^ 2)⁻¹ * (Real.sqrt (1 + (y 0) ^ 2))⁻¹ := by positivity
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hsmooth : IsLSmooth rank2WitnessObj 5 := by
    refine isLSmooth_of_norm_hessianOperator_le contDiff_rank2WitnessObj (by norm_num) fun y ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    have hsymm : ∀ u z : EuclideanSpace ℝ (Fin 4),
        ⟪TauCeti.hessianOperator rank2WitnessObj y u, z⟫_ℝ =
          ⟪u, TauCeti.hessianOperator rank2WitnessObj y z⟫_ℝ := fun u z ↦ by
      have hadj : ContinuousLinearMap.adjoint (TauCeti.hessianOperator rank2WitnessObj y) =
          TauCeti.hessianOperator rank2WitnessObj y :=
        contDiff_rank2WitnessObj.contDiffAt.isSelfAdjoint_hessianOperator
      simpa [hadj] using (ContinuousLinearMap.adjoint_inner_right
        (TauCeti.hessianOperator rank2WitnessObj y) u z).symm
    have hbilin : ∀ u z : EuclideanSpace ℝ (Fin 4),
        ⟪u, TauCeti.hessianOperator rank2WitnessObj y z⟫_ℝ =
          (2 + (1 + (y 0) ^ 2)⁻¹ * (Real.sqrt (1 + (y 0) ^ 2))⁻¹) * u 0 * z 0 +
            5 * u 1 * z 1 := fun u z ↦ by
      have hpol : ⟪u, TauCeti.hessianOperator rank2WitnessObj y z⟫_ℝ =
          (1 / 2 : ℝ) * (⟪u + z, TauCeti.hessianOperator rank2WitnessObj y (u + z)⟫_ℝ -
            ⟪u, TauCeti.hessianOperator rank2WitnessObj y u⟫_ℝ -
            ⟪z, TauCeti.hessianOperator rank2WitnessObj y z⟫_ℝ) := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← hsymm u z,
          real_inner_comm (TauCeti.hessianOperator rank2WitnessObj y u) z]
        ring
      rw [hpol, hessianOperator_rank2WitnessObj y (u + z), hessianOperator_rank2WitnessObj y u,
        hessianOperator_rank2WitnessObj y z]
      simp only [PiLp.add_apply]
      ring
    have hHw_eq : TauCeti.hessianOperator rank2WitnessObj y w =
        ((2 + (1 + (y 0) ^ 2)⁻¹ * (Real.sqrt (1 + (y 0) ^ 2))⁻¹) * w 0) •
          EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
        (5 * w 1) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
      refine ext_inner_right ℝ fun z ↦ ?_
      rw [hsymm, hbilin w z]
      simp only [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
        conj_trivial]
      ring
    have hcoeff0_pos : 0 < 2 + (1 + (y 0) ^ 2)⁻¹ * (Real.sqrt (1 + (y 0) ^ 2))⁻¹ := by
      positivity
    have hcoeff0_le : 2 + (1 + (y 0) ^ 2)⁻¹ * (Real.sqrt (1 + (y 0) ^ 2))⁻¹ ≤ 3 := by
      have h1 : (1 + (y 0) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg (y 0)])
      have h2 : (Real.sqrt (1 + (y 0) ^ 2))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (y 0)]))
      have hmul : (1 + (y 0) ^ 2)⁻¹ * (Real.sqrt (1 + (y 0) ^ 2))⁻¹ ≤ 1 := by
        nlinarith [show 0 ≤ (1 + (y 0) ^ 2)⁻¹ by positivity,
          show 0 ≤ (Real.sqrt (1 + (y 0) ^ 2))⁻¹ by positivity]
      linarith
    have hsq_le : ‖TauCeti.hessianOperator rank2WitnessObj y w‖ ^ 2 ≤ (5 * ‖w‖) ^ 2 := by
      rw [hHw_eq, EuclideanSpace.norm_sq_eq]
      have hw_sq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      have hsingle0 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
          WithLp.toLp 2 ![1, 0, 0, 0] := by
        ext i; fin_cases i <;> rfl
      have hsingle1 : (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) =
          WithLp.toLp 2 ![0, 1, 0, 0] := by
        ext i; fin_cases i <;> rfl
      rw [hsingle0, hsingle1]
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs]
      have hc2 : (2 + (1 + (y 0) ^ 2)⁻¹ * (Real.sqrt (1 + (y 0) ^ 2))⁻¹) ^ 2 ≤ 25 := by
        nlinarith
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hnot_sc : ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ rank2WitnessObj := by
    intro μ hμ hsc
    have hmid := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 4)))
      (mem_univ (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h0 : rank2WitnessObj 0 = 0 := by simp [rank2WitnessObj]
    have he2 : rank2WitnessObj (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0 := by
      simp [rank2WitnessObj]
    have hmid_val : rank2WitnessObj ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 4)) +
        (1 / 2 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0 := by
      simp [rank2WitnessObj]
    have hdist : ‖(0 : EuclideanSpace ℝ (Fin 4)) - EuclideanSpace.single (2 : Fin 4) (1 : ℝ)‖ =
        1 := by
      simp [norm_neg]
    simp only [smul_eq_mul, h0, he2, hmid_val, hdist] at hmid
    linarith
  have hmin_zero : IsMinOn rank2WitnessObj Set.univ (0 : EuclideanSpace ℝ (Fin 4)) := by
    intro y _
    have h0 : rank2WitnessObj 0 = 0 := by simp [rank2WitnessObj]
    rw [h0]
    exact rank2WitnessObj_nonneg y
  have hmin_iff : ∀ y : EuclideanSpace ℝ (Fin 4),
      IsMinOn rank2WitnessObj Set.univ y ↔ y ∈ rank2Subspaceᗮ := by
    intro y
    rw [← rank2WitnessObj_eq_zero_iff]
    refine ⟨fun hy ↦ le_antisymm ?_ (rank2WitnessObj_nonneg y), fun hy y' _ ↦ ?_⟩
    · have hle : rank2WitnessObj y ≤ rank2WitnessObj 0 :=
        hy (mem_univ (0 : EuclideanSpace ℝ (Fin 4)))
      have h0 : rank2WitnessObj 0 = 0 := by simp [rank2WitnessObj]
      linarith
    · rw [hy]
      exact rank2WitnessObj_nonneg y'
  have hpl_obj : TauCeti.IsPolyakLojasiewicz 2 0 rank2WitnessObj (gradient rank2WitnessObj) := by
    have h0 : rank2WitnessObj 0 = 0 := by simp [rank2WitnessObj]
    simpa [h0] using hcnsc.isPolyakLojasiewicz (by norm_num) hmin_zero
  have hpl : ∀ y : EuclideanSpace ℝ (Fin 4),
      4 * rank2WitnessObj y ≤ ‖gradient rank2WitnessObj y‖ ^ 2 := by
    intro y
    have h := hpl_obj.2 y
    linarith
  let y₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 2, -3]
  have hgd : ∀ k : ℕ,
      rank2WitnessObj (constStepGdIter rank2WitnessObj (1 / 5) y₀ k) ≤
        (3 / 5 : ℝ) ^ k * rank2WitnessObj y₀ ∧
        constStepGdIter rank2WitnessObj (1 / 5) y₀ k 2 = 2 ∧
        constStepGdIter rank2WitnessObj (1 / 5) y₀ k 3 = -3 := by
    intro k
    have hrate := hcnsc.constStepGdIter_sub_isMinOn_le (by norm_num) hsmooth hmin_zero y₀ k
    have h0 : rank2WitnessObj 0 = 0 := by simp [rank2WitnessObj]
    rw [h0, sub_zero, show (1 - (2 : ℝ) / 5) = 3 / 5 by norm_num] at hrate
    have horth := hcnsc.starProjection_orthogonal_constStepGdIter (1 / 5) y₀ k
    have horth2 : ∀ x : EuclideanSpace ℝ (Fin 4),
        (rank2Subspaceᗮ.starProjection x) 2 = x 2 := fun x ↦ by
      have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 2)
        (Submodule.starProjection_add_starProjection_orthogonal (K := rank2Subspace) x)
      have hp2 : (rank2Subspace.starProjection x) 2 = 0 := by
        rw [starProjection_rank2Subspace]
        simp
      simp only [PiLp.add_apply, hp2, zero_add] at h
      exact h
    have horth3 : ∀ x : EuclideanSpace ℝ (Fin 4),
        (rank2Subspaceᗮ.starProjection x) 3 = x 3 := fun x ↦ by
      have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3)
        (Submodule.starProjection_add_starProjection_orthogonal (K := rank2Subspace) x)
      have hp3 : (rank2Subspace.starProjection x) 3 = 0 := by
        rw [starProjection_rank2Subspace]
        simp
      simp only [PiLp.add_apply, hp3, zero_add] at h
      exact h
    have hk2 : constStepGdIter rank2WitnessObj (1 / 5) y₀ k 2 = 2 := by
      have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 2) horth
      rw [horth2, horth2] at h1
      simpa [y₀] using h1
    have hk3 : constStepGdIter rank2WitnessObj (1 / 5) y₀ k 3 = -3 := by
      have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3) horth
      rw [horth3, horth3] at h1
      simpa [y₀] using h1
    exact ⟨by simpa using hrate, hk2, hk3⟩
  exact ⟨rank2Subspace, rank2WitnessObj, rfl, hne_bot, hne_top, rfl, hcnsc, hsmooth, hpl_obj,
    hnot_sc, hmin_iff, hpl, hgd⟩

end Rank2Witness

end Optimization
