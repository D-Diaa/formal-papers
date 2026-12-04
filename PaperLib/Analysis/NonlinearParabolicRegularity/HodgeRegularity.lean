module

public import PaperLib.Analysis.NonlinearParabolicRegularity.DomainRegularity
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainTrace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# All-Order Elliptic Regularity for the Tangential Hodge Laplacian on Smooth Bounded Domains

This module proves all-order `W^{k+2,2}(Ω)` regularity for weak solutions of the tangential
Hodge–Laplacian problem on any smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`):

* `hodgeForm`: the symmetric bilinear form
  `E(V, W) = ∑_i ∫_Ω ⟨∇V_i, ∇W_i⟩ - ∑_{i,j} ∫_{∂Ω} ⟨D(∇ρ)(b_j), b_i⟩ Tr(V_j) Tr(W_i) dσ`,
  where `ρ` is a global smooth defining function for `Ω` with `‖∇ρ‖ = 1` on `∂Ω`.
* `IsTanVec`: tangentiality condition `∑_i ⟨∇ρ, b_i⟩ Tr(V_i) = 0` a.e. on `∂Ω`.
* `IsHodgeWeakSol`: weak tangential Hodge–Laplacian solution `E(V, W) = ∑_i ∫_Ω f_i W_i` for
  all tangential `W`.
* `exists_wkp_of_isHodgeWeakSol`: for every `k : ℕ`, if `f_i ∈ W^{k,2}(Ω)` and `V` satisfies
  `IsHodgeWeakSol`, then each component `V_i` lifts to `W^{k+2,2}(Ω)`.

The proof constructs a finite smooth partition of unity subordinate to local Householder moving
frames adapted to `∇ρ` near `∂Ω` (and the standard frame in the interior), reduces each rotated
frame component to a scalar Dirichlet (`α = 0`) or Neumann (`α ≠ 0`) divergence-form equation
`IsDomainDivSol` via `ibp_w1p_mul_contDiff` and `mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero`,
and invokes `exists_wkp_of_isDomainDivSol`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal ContDiff Distributions InnerProductSpace BigOperators Manifold

namespace TauCeti.PDE

/-! ### Section 1: Tangential Hodge bilinear form and smooth-multiplication helpers -/

/-- The tangential Hodge bilinear form associated with a global smooth defining function `ρ` of
a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
def hodgeForm {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (V W : Fin n → W1p volume Ω 2) : ℝ :=
  (∑ i : Fin n, ∫ x in (Ω : Set _), ⟪W1p.gradient (V i) x, W1p.gradient (W i) x⟫_ℝ) -
    ∑ i : Fin n, ∑ j : Fin n,
      ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
          EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        smoothDomainTrace hn hΩ (V j) x * smoothDomainTrace hn hΩ (W i) x
        ∂(surfaceMeasure (Ω : Set _))

/-- Tangential boundary condition for an `H¹` vector field `V : Fin n → W^{1,2}(Ω)`:
`∑_i ⟨∇ρ, b_i⟩ Tr(V_i) = 0` almost everywhere on `∂Ω`. -/
def IsTanVec {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : Fin n → W1p volume Ω 2) : Prop :=
  ∀ᵐ x ∂(surfaceMeasure (Ω : Set _)),
    ∑ i : Fin n, ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
      smoothDomainTrace hn hΩ (V i) x = 0

/-- Weak solution of the tangential Hodge–Laplacian problem `E(V, W) = ∑_i ∫_Ω f_i W_i` for all
tangential `W : Fin n → W^{1,2}(Ω)`. -/
def IsHodgeWeakSol {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (V : Fin n → W1p volume Ω 2) : Prop :=
  IsTanVec hn hΩ ρ V ∧
    ∀ W : Fin n → W1p volume Ω 2, IsTanVec hn hΩ ρ W →
      hodgeForm hn hΩ ρ V W =
        ∑ i : Fin n, ∫ x in (Ω : Set _), f i x * W1p.value (W i) x

theorem hodgeForm_def {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (V W : Fin n → W1p volume Ω 2) :
    hodgeForm hn hΩ ρ V W =
      (∑ i : Fin n, ∫ x in (Ω : Set _), ⟪W1p.gradient (V i) x, W1p.gradient (W i) x⟫_ℝ) -
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
              EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
            smoothDomainTrace hn hΩ (V j) x * smoothDomainTrace hn hΩ (W i) x
            ∂(surfaceMeasure (Ω : Set _)) := by
  rw [hodgeForm]

theorem isTanVec_iff {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (V : Fin n → W1p volume Ω 2) :
    IsTanVec hn hΩ ρ V ↔
      ∀ᵐ x ∂(surfaceMeasure (Ω : Set _)),
        ∑ i : Fin n, ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
          smoothDomainTrace hn hΩ (V i) x = 0 := by
  rw [IsTanVec]

theorem isHodgeWeakSol_iff {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (V : Fin n → W1p volume Ω 2) :
    IsHodgeWeakSol hn hΩ ρ f V ↔
      IsTanVec hn hΩ ρ V ∧
        ∀ W : Fin n → W1p volume Ω 2, IsTanVec hn hΩ ρ W →
          hodgeForm hn hΩ ρ V W =
            ∑ i : Fin n, ∫ x in (Ω : Set _), f i x * W1p.value (W i) x := by
  rw [IsHodgeWeakSol]

theorem hessian_gradient_symm {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (x v w : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (gradient ρ) x v, w⟫_ℝ = ⟪fderiv ℝ (gradient ρ) x w, v⟫_ℝ := by
  have hfd : fderiv ℝ (gradient ρ) x =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ ρ) x) := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
      (hρ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have h1 : ∀ u z, ⟪fderiv ℝ (gradient ρ) x u, z⟫_ℝ = fderiv ℝ (fderiv ℝ ρ) x u z := fun u z ↦ by
    rw [hfd, ContinuousLinearMap.comp_apply]
    exact InnerProductSpace.toDual_symm_apply
  rw [h1 v w, h1 w v]
  exact (hρ.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem hodgeForm_symm {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (V W : Fin n → W1p volume Ω 2) :
    hodgeForm hn hΩ ρ V W = hodgeForm hn hΩ ρ W V := by
  unfold hodgeForm
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact real_inner_comm _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hessian_gradient_symm hρ x]
    ring

@[simp]
theorem isTanVec_zero {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsTanVec hn hΩ ρ 0 := by
  have h0 : smoothDomainTrace hn hΩ 0 = 0 := map_zero _
  filter_upwards [Lp.coeFn_zero ℝ 2
    (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change ⟪gradient ρ x, _⟫_ℝ * smoothDomainTrace hn hΩ 0 x = 0
  rw [h0, hx, Pi.zero_apply, mul_zero]

theorem isTanVec_add {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {V W : Fin n → W1p volume Ω 2}
    (hV : IsTanVec hn hΩ ρ V) (hW : IsTanVec hn hΩ ρ W) :
    IsTanVec hn hΩ ρ (V + W) := by
  have htr : ∀ i, smoothDomainTrace hn hΩ (V i + W i) =ᵐ[surfaceMeasure (Ω : Set _)]
      fun x ↦ smoothDomainTrace hn hΩ (V i) x + smoothDomainTrace hn hΩ (W i) x := fun i ↦ by
    rw [map_add]; exact Lp.coeFn_add _ _
  filter_upwards [hV, hW, ae_all_iff.mpr htr] with x hxV hxW hadd
  have heq : ∑ i : Fin n, ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
      smoothDomainTrace hn hΩ ((V + W) i) x =
      (∑ i : Fin n, ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        smoothDomainTrace hn hΩ (V i) x) +
      (∑ i : Fin n, ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        smoothDomainTrace hn hΩ (W i) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ * smoothDomainTrace hn hΩ (V i + W i) x = _
    rw [hadd i, mul_add]
  rw [heq, hxV, hxW, add_zero]

theorem isTanVec_smul {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {V : Fin n → W1p volume Ω 2}
    (hV : IsTanVec hn hΩ ρ V) :
    IsTanVec hn hΩ ρ (c • V) := by
  have htr : ∀ i, smoothDomainTrace hn hΩ (c • V i) =ᵐ[surfaceMeasure (Ω : Set _)]
      fun x ↦ c * smoothDomainTrace hn hΩ (V i) x := fun i ↦ by
    rw [map_smul]; exact Lp.coeFn_smul c _
  filter_upwards [hV, ae_all_iff.mpr htr] with x hxV hsm
  have heq : ∑ i : Fin n, ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
      smoothDomainTrace hn hΩ ((c • V) i) x =
      c * ∑ i : Fin n, ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        smoothDomainTrace hn hΩ (V i) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ * smoothDomainTrace hn hΩ (c • V i) x = _
    rw [hsm i]; ring
  rw [heq, hxV, mul_zero]

@[simp]
theorem hodgeForm_zero_left {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (W : Fin n → W1p volume Ω 2) :
    hodgeForm hn hΩ ρ 0 W = 0 := by
  unfold hodgeForm
  have h1 : ∀ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (0 : W1p volume Ω 2) x, W1p.gradient (W i) x⟫_ℝ = 0 := fun i ↦ by
    have hg0 : W1p.gradient (0 : W1p volume Ω 2) = 0 := by rw [← W1p.gradientL_apply, map_zero]
    rw [hg0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    change ⟪(0 : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x, _⟫_ℝ = 0
    rw [hx, Pi.zero_apply, inner_zero_left]
  have h2 : ∀ i j : Fin n, ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
      smoothDomainTrace hn hΩ (0 : W1p volume Ω 2) x * smoothDomainTrace hn hΩ (W i) x
      ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) = 0 := fun i j ↦ by
    have ht0 : smoothDomainTrace hn hΩ 0 = 0 := map_zero _
    rw [ht0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    change _ * (0 : Lp ℝ 2 (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))) x * _ = 0
    rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  simp only [Pi.zero_apply, h1, h2, Finset.sum_const_zero, sub_self]

@[simp]
theorem isHodgeWeakSol_zero {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHodgeWeakSol hn hΩ ρ 0 0 := by
  refine ⟨isTanVec_zero hn hΩ ρ, fun W _ ↦ ?_⟩
  rw [hodgeForm_zero_left]
  symm
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
  change (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x *
    W1p.value (W i) x = 0
  rw [hx, Pi.zero_apply, zero_mul]

/-- Smooth multiplication on `W^{k,2}(Ω)` for any globally smooth `ψ : ℝⁿ → ℝ` and smooth bounded
domain `Ω`. -/
private abbrev smulWkp {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℕ) {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 k :=
  Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) k hψ.contDiffOn

/-- Smooth multiplication on `W^{1,2}(Ω)` typed explicitly on `W1p volume Ω 2`. -/
private def smulW1p {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 :=
  Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) 1 hψ.contDiffOn

private theorem value_smulW1p_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (u : W1p volume Ω 2) :
    W1p.value (smulW1p hΩ hψ u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ψ x * W1p.value u x := by
  let u1 : Wkp volume Ω 2 1 := u
  have h := Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) 1
    hψ.contDiffOn u1
  rwa [Wkp.value_one, Wkp.value_one] at h

private theorem gradient_smulW1p_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (u : W1p volume Ω 2) :
    W1p.gradient (smulW1p hΩ hψ u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ψ x • W1p.gradient u x + W1p.value u x • gradient ψ x := by
  have hgψ_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  obtain ⟨M₁, hM₁⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hψ.continuous.norm.continuousOn
  obtain ⟨M₂, hM₂⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hgψ_cont.norm.continuousOn
  set M : ℝ := max 0 (max M₁ M₂)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hMψ : ∀ x ∈ (Ω : Set _), |ψ x| ≤ M := fun x hx ↦
    (by simpa [Real.norm_eq_abs] using hM₁ x (subset_closure hx) : |ψ x| ≤ M₁).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hMg : ∀ x ∈ (Ω : Set _), ‖gradient ψ x‖ ≤ M := fun x hx ↦
    (by simpa using hM₂ x (subset_closure hx) : ‖gradient ψ x‖ ≤ M₂).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hval2 : (W1p.value (W1p.contDiffSMul ψ hψ hM0 hMψ hMg u) : _ → ℝ) =ᵐ[
      volume.restrict (Ω : Set _)] fun x ↦ ψ x * W1p.value u x :=
    (W1p.value_contDiffSMul_ae hψ hM0 hMψ hMg u).mono fun x hx ↦ by
      simpa only [smul_eq_mul] using hx
  have heq : smulW1p hΩ hψ u = W1p.contDiffSMul ψ hψ hM0 hMψ hMg u :=
    W1p.ext_value (Lp.ext ((value_smulW1p_ae hΩ hψ u).trans (Filter.EventuallyEq.symm hval2)))
  rw [heq]
  exact W1p.gradient_contDiffSMul_ae hψ hM0 hMψ hMg u

/-- The boundary trace of `ψ • u` (`ψ ∈ C^∞(ℝⁿ)`) equals `ψ * Tr(u)` almost everywhere on `∂Ω`. -/
theorem smoothDomainTrace_contDiffOnSMulL_ae {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (u : W1p volume Ω 2) :
    smoothDomainTrace hn hΩ (Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure
        (subset_univ _) 1 hψ.contDiffOn u) =ᵐ[surfaceMeasure (Ω : Set _)]
      fun x ↦ ψ x * smoothDomainTrace hn hΩ u x := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  have hfin_surf : IsFiniteMeasure (surfaceMeasure S) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hfr_cpt : IsCompact (frontier S) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := hfr_cpt.exists_bound_of_continuousOn hψ.continuous.norm.continuousOn
  have hψ_top : MemLp ψ ∞ (surfaceMeasure S) :=
    memLp_top_of_bound hψ.continuous.aestronglyMeasurable (max 0 M) <|
      (ae_surfaceMeasure_frontier S).mono fun x hx ↦
        (by simpa using hM x hx : ‖ψ x‖ ≤ M).trans (le_max_right _ _)
  let L₁ : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (surfaceMeasure S) :=
    (smoothDomainTrace hn hΩ).comp (smulW1p hΩ hψ)
  let L₂ : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (surfaceMeasure S) :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).holderL (surfaceMeasure S) ∞ 2 2
      (hψ_top.toLp ψ)).comp (smoothDomainTrace hn hΩ)
  have hL₂_ae : ∀ w : W1p volume Ω 2,
      L₂ w =ᵐ[surfaceMeasure S] fun x ↦ ψ x * smoothDomainTrace hn hΩ w x := fun w ↦ by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
      (hψ_top.toLp ψ) (smoothDomainTrace hn hΩ w), hψ_top.coeFn_toLp] with x h1 h2
    simp only [L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h1 ⊢
    rw [h1, h2]
  have hEq : L₁ u = L₂ u := by
    refine (denseRange_restrictL_ofTestFunctionₗ_smoothDomain hn hΩ).induction_on u
      (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
    let wφ : W1p volume Ω 2 :=
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (le_top : Ω ≤ ⊤) (p := 2) φ
    have htr_w := smoothDomainTrace_ae_eq_of_continuousOn hn hΩ φ.continuous.continuousOn hval
    have hval_sm : W1p.value (smulW1p hΩ hψ wφ) =ᵐ[volume.restrict S] fun x ↦ ψ x * φ x := by
      filter_upwards [value_smulW1p_ae hΩ hψ wφ, hval] with x h1 h2
      rw [h1, h2]
    have htr_sm := smoothDomainTrace_ae_eq_of_continuousOn hn hΩ
      (hψ.continuous.mul φ.continuous).continuousOn hval_sm
    refine Lp.ext ?_
    filter_upwards [htr_sm, hL₂_ae wφ, htr_w] with x h1 h2 h3
    change smoothDomainTrace hn hΩ (smulW1p hΩ hψ wφ) x = L₂ wφ x
    rw [h1, h2, h3]
    rfl
  exact (by rw [← hEq] : (L₁ u : _ → ℝ) =ᵐ[surfaceMeasure S] L₂ u).trans (hL₂_ae u)

private theorem smoothDomainTrace_smulW1p_ae {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (u : W1p volume Ω 2) :
    smoothDomainTrace hn hΩ (smulW1p hΩ hψ u) =ᵐ[surfaceMeasure (Ω : Set _)]
      fun x ↦ ψ x * smoothDomainTrace hn hΩ u x :=
  smoothDomainTrace_contDiffOnSMulL_ae hn hΩ hψ u

/-- Extract the weak partial derivative `∂_m w ∈ W^{k,2}(Ω)` from `w ∈ W^{k+1,2}(Ω)`. -/
private theorem exists_wkp_partialDeriv {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (k : ℕ) (w : Wkp volume Ω 2 (k + 1)) (m : Fin n) :
    ∃ d : Wkp volume Ω 2 k,
      (Wkp.value k d : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ ⟪W1p.gradient (Wkp.firstOrder k w) x, EuclideanSpace.basisFun (Fin n) ℝ m⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value k w (b m)
  refine ⟨d, ?_⟩
  have h1 : HasWeakLineDerivOn volume Ω (Wkp.value (k + 1) w)
      (fun x ↦ ⟪W1p.gradient (Wkp.firstOrder k w) x, b m⟫_ℝ) (b m) := by
    have hwf := (W1p.hasWeakFDerivOn (Wkp.firstOrder k w)).hasWeakLineDerivOn (b m)
    rw [Wkp.value_firstOrder] at hwf
    exact hwf.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
  exact hd.ae_eq h1

/-! ### Section 2: Local Householder moving frame adapted to `∇ρ` -/

/-- Householder reflection across `w⊥`: `H(w)(v) = (2 / ‖w‖²) ⟨v, w⟩ w - v`. -/
private def householderVec {n : ℕ} (w v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (2 / ‖w‖ ^ 2 * ⟪v, w⟫_ℝ) • w - v

private theorem householderVec_inner {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪householderVec w v₁, householderVec w v₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ := by
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  simp only [householderVec, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm w v₁, real_inner_comm w v₂]
  field_simp [hwn]
  ring

private theorem householderVec_invol {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    householderVec w (householderVec w v) = v := by
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  simp only [householderVec, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcoeff : 2 / ‖w‖ ^ 2 * (2 / ‖w‖ ^ 2 * ⟪v, w⟫_ℝ * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ) =
      2 / ‖w‖ ^ 2 * ⟪v, w⟫_ℝ := by
    field_simp [hwn]; ring
  rw [hcoeff]
  abel

private theorem householderVec_apply_unit {n : ℕ} {e₀ u : EuclideanSpace ℝ (Fin n)}
    (he₀ : ‖e₀‖ = 1) (hu : ‖u‖ = 1) (hne : u + e₀ ≠ 0) :
    householderVec (u + e₀) e₀ = u := by
  have hnorm_sq : ‖u + e₀‖ ^ 2 = 2 * (1 + ⟪u, e₀⟫_ℝ) := by
    rw [norm_add_sq_real, hu, he₀]; ring
  have hwn : ‖u + e₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hinn : ⟪e₀, u + e₀⟫_ℝ = 1 + ⟪u, e₀⟫_ℝ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, he₀, real_inner_comm]; ring
  have hcoeff : 2 / ‖u + e₀‖ ^ 2 * ⟪e₀, u + e₀⟫_ℝ = 1 := by
    rw [hnorm_sq] at hwn
    have h1 : 1 + ⟪u, e₀⟫_ℝ ≠ 0 := fun h ↦ hwn (by rw [h, mul_zero])
    rw [hinn, hnorm_sq]
    field_simp [h1]
  simp only [householderVec, hcoeff, one_smul, add_sub_cancel_right]

/-- Local orthogonal moving frame around any boundary point `x₀ ∈ frontier Ω`: produces an open
neighborhood `U` of `x₀` and smooth functions `Q : Fin n → Fin n → ℝⁿ → ℝ` on `U` that form an
orthogonal matrix at every `x ∈ U` with first column `Q i 0 x = ⟨∇ρ x, b i⟩` on `frontier Ω ∩ U`. -/
private theorem exists_localMovingFrame {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier (Ω : Set _)) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (Q : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧
      (∀ i α, ContDiffOn ℝ ∞ (Q i α) U) ∧
      (∀ x ∈ U, ∀ α β, ∑ i : Fin n, Q i α x * Q i β x = if α = β then 1 else 0) ∧
      (∀ x ∈ U, ∀ i j, ∑ α : Fin n, Q i α x * Q j α x = if i = j then 1 else 0) ∧
      (∀ x ∈ frontier (Ω : Set _) ∩ U, ∀ i,
        Q i ⟨0, by omega⟩ x = ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i0 : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := b i0
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, b.orthonormal.1 i0]
  let u₀ : EuclideanSpace ℝ (Fin n) := gradient ρ x₀
  have hu₀ : ‖u₀‖ = 1 := hρ_norm x₀ hx₀
  -- Fixed orthogonal involution `R₀` sending `e₀` to `u₀`.
  let R₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    if h : u₀ + e₀ = 0 then -LinearMap.id
    else
      { toFun := householderVec (u₀ + e₀)
        map_add' := fun v₁ v₂ ↦ by
          simp only [householderVec, inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun c v ↦ by
          simp only [householderVec, real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
          congr 1; congr 1; ring }
  have hR₀_inner : ∀ v₁ v₂, ⟪R₀ v₁, R₀ v₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ := fun v₁ v₂ ↦ by
    by_cases h : u₀ + e₀ = 0
    · simp [R₀, h]
    · simp only [R₀, dite_eq_right h, LinearMap.coe_mk, AddHom.coe_mk]
      exact householderVec_inner h v₁ v₂
  have hR₀_invol : ∀ v, R₀ (R₀ v) = v := fun v ↦ by
    by_cases h : u₀ + e₀ = 0
    · simp [R₀, h]
    · simp only [R₀, dite_eq_right h, LinearMap.coe_mk, AddHom.coe_mk]
      exact householderVec_invol h v
  have hR₀_e₀ : R₀ e₀ = u₀ := by
    by_cases h : u₀ + e₀ = 0
    · simp only [R₀, dite_eq_left h, LinearMap.neg_apply, LinearMap.id_apply]
      exact (eq_neg_of_add_eq_zero_left h).symm
    · simp only [R₀, dite_eq_right h, LinearMap.coe_mk, AddHom.coe_mk]
      exact householderVec_apply_unit he₀ hu₀ h
  have hR₀_cd : ContDiff ℝ ∞ (fun v ↦ R₀ v) := R₀.toContinuousLinearMap.contDiff
  have hgrad_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | (1 / 2 : ℝ) < ‖gradient ρ x‖ ∧ (1 / 2 : ℝ) < ⟪(‖gradient ρ x‖⁻¹) • gradient ρ x, u₀⟫_ℝ}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {x | (1 / 2 : ℝ) < ‖gradient ρ x‖} :=
      isOpen_lt continuous_const hgrad_cd.continuous.norm
    have hinv : ContinuousOn (fun x ↦ ‖gradient ρ x‖⁻¹) {x | (1 / 2 : ℝ) < ‖gradient ρ x‖} :=
      hgrad_cd.continuous.norm.continuousOn.inv₀ fun x hx ↦ by
        have hlt : (1 / 2 : ℝ) < ‖gradient ρ x‖ := hx
        linarith
    have hcont : ContinuousOn (fun x ↦ ⟪(‖gradient ρ x‖⁻¹) • gradient ρ x, u₀⟫_ℝ)
        {x | (1 / 2 : ℝ) < ‖gradient ρ x‖} :=
      (hinv.smul hgrad_cd.continuous.continuousOn).inner continuousOn_const
    have h2 := hcont.isOpen_inter_preimage h1 (isOpen_Ioi (a := (1 / 2 : ℝ)))
    simpa [U, Set.inter_def, Set.mem_preimage] using h2
  have hx₀U : x₀ ∈ U := by
    refine ⟨by change (1 / 2 : ℝ) < ‖u₀‖; rw [hu₀]; norm_num, ?_⟩
    change (1 / 2 : ℝ) < ⟪‖u₀‖⁻¹ • u₀, u₀⟫_ℝ
    rw [hu₀, inv_one, one_smul, real_inner_self_eq_norm_sq, hu₀]
    norm_num
  let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ R₀ ((‖gradient ρ x‖⁻¹) • gradient ρ x)
  have hu_norm : ∀ x ∈ U, ‖u x‖ = 1 := fun x hx ↦ by
    have hpos : 0 < ‖gradient ρ x‖ := by linarith [hx.1]
    have h1 : ‖u x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hR₀_inner, real_inner_self_eq_norm_sq, norm_smul,
        norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne', one_pow]
    nlinarith [norm_nonneg (u x)]
  have hu_e₀_gt : ∀ x ∈ U, (1 / 2 : ℝ) < ⟪u x, e₀⟫_ℝ := fun x hx ↦ by
    have h1 : ⟪u x, e₀⟫_ℝ = ⟪R₀ (u x), R₀ e₀⟫_ℝ := (hR₀_inner _ _).symm
    rw [h1, hR₀_invol, hR₀_e₀]
    exact hx.2
  have hw_ne : ∀ x ∈ U, u x + e₀ ≠ 0 := fun x hx h0 ↦ by
    have hsq : ‖u x + e₀‖ ^ 2 = 2 * (1 + ⟪u x, e₀⟫_ℝ) := by
      rw [norm_add_sq_real, hu_norm x hx, he₀]; ring
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    linarith [hu_e₀_gt x hx]
  have hu_cd : ContDiffOn ℝ ∞ u U := by
    have hnorm_cd : ContDiffOn ℝ ∞ (fun x ↦ ‖gradient ρ x‖) U :=
      hgrad_cd.contDiffOn.norm ℝ fun x hx ↦ norm_ne_zero_iff.mp (by linarith [hx.1])
    have hinv_cd : ContDiffOn ℝ ∞ (fun x ↦ ‖gradient ρ x‖⁻¹) U :=
      hnorm_cd.inv fun x hx ↦ by linarith [hx.1]
    exact hR₀_cd.comp_contDiffOn (hinv_cd.smul hgrad_cd.contDiffOn)
  let Qv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x v ↦ R₀ (householderVec (u x + e₀) v)
  have hQv_inner : ∀ x ∈ U, ∀ v₁ v₂, ⟪Qv x v₁, Qv x v₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ := fun x hx v₁ v₂ ↦ by
    rw [hR₀_inner, householderVec_inner (hw_ne x hx)]
  have hQv_e₀ : ∀ x ∈ U, Qv x e₀ = (‖gradient ρ x‖⁻¹) • gradient ρ x := fun x hx ↦ by
    simp only [Qv, householderVec_apply_unit he₀ (hu_norm x hx) (hw_ne x hx), u, hR₀_invol]
  let Q : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i α x ↦ ⟪b i, Qv x (b α)⟫_ℝ
  have hQ_cd : ∀ i α, ContDiffOn ℝ ∞ (Q i α) U := fun i α ↦ by
    have hw_cd : ContDiffOn ℝ ∞ (fun x ↦ u x + e₀) U := hu_cd.add contDiffOn_const
    have hsq_cd : ContDiffOn ℝ ∞ (fun x ↦ ‖u x + e₀‖ ^ 2) U := by
      have : (fun x ↦ ‖u x + e₀‖ ^ 2) = fun x ↦ ⟪u x + e₀, u x + e₀⟫_ℝ :=
        funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
      rw [this]
      exact hw_cd.inner ℝ hw_cd
    have hinv_sq : ContDiffOn ℝ ∞ (fun x ↦ 2 / ‖u x + e₀‖ ^ 2) U :=
      contDiffOn_const.div hsq_cd fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw_ne x hx))
    have hhh_cd : ContDiffOn ℝ ∞ (fun x ↦ householderVec (u x + e₀) (b α)) U :=
      ((hinv_sq.mul (contDiffOn_const.inner ℝ hw_cd)).smul hw_cd).sub contDiffOn_const
    exact contDiffOn_const.inner ℝ (hR₀_cd.comp_contDiffOn hhh_cd)
  refine ⟨U, Q, hU_open, hx₀U, hQ_cd, fun x hx α β ↦ ?_, fun x hx i j ↦ ?_, fun x hx i ↦ ?_⟩
  · have hexp := b.sum_inner_mul_inner (Qv x (b α)) (Qv x (b β))
    have hsum : ∑ i : Fin n, Q i α x * Q i β x = ⟪Qv x (b α), Qv x (b β)⟫_ℝ := by
      rw [← hexp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Q, real_inner_comm (b i)]
    rw [hsum, hQv_inner x hx, orthonormal_iff_ite.mp b.orthonormal]
  · -- Columns of `Q` form an orthonormal basis, so rows are also orthonormal.
    let Qlin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := Qv x
        map_add' := fun v₁ v₂ ↦ by
          simp only [Qv, householderVec, inner_add_left, mul_add, add_smul]
          rw [← map_add]; congr 1; abel
        map_smul' := fun c v ↦ by
          simp only [Qv, householderVec, real_inner_smul_left, RingHom.id_apply]
          rw [← map_smul]; congr 1; rw [smul_sub, smul_smul]; congr 2; ring }
    let Qiso : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearIsometry.toLinearIsometryEquiv
        { toLinearMap := Qlin
          norm_map' := fun v ↦ by
            have h1 : ‖Qlin v‖ ^ 2 = ‖v‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
              exact hQv_inner x hx v v
            nlinarith [norm_nonneg (Qlin v), norm_nonneg v] } rfl
    have hQiso_apply : ∀ v, Qiso v = Qv x v := fun _ ↦ rfl
    have hexp := b.sum_inner_mul_inner (Qiso.symm (b i)) (Qiso.symm (b j))
    have hsum : ∑ α : Fin n, Q i α x * Q j α x = ⟪Qiso.symm (b i), Qiso.symm (b j)⟫_ℝ := by
      rw [← hexp]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hi : Q i α x = ⟪Qiso.symm (b i), b α⟫_ℝ := by
        have h := Qiso.inner_map_map (Qiso.symm (b i)) (b α)
        rw [Qiso.apply_symm_apply, hQiso_apply] at h
        exact h
      have hj : Q j α x = ⟪b α, Qiso.symm (b j)⟫_ℝ := by
        have h := Qiso.inner_map_map (b α) (Qiso.symm (b j))
        rw [Qiso.apply_symm_apply, hQiso_apply, real_inner_comm] at h
        exact h
      rw [hi, hj]
    rw [hsum, Qiso.symm.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
  · dsimp only [Q]
    change ⟪b i, Qv x e₀⟫_ℝ = ⟪gradient ρ x, b i⟫_ℝ
    rw [hQv_e₀ x hx.2, hρ_norm x hx.1, inv_one, one_smul, real_inner_comm]

/-! ### Section 3: Unified local moving-frame reduction to scalar elliptic regularity -/

private theorem integrableOn_mul_lp2 {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (a bLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IntegrableOn (fun x ↦ g x * a x * bLp x) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hg.norm.continuousOn
  have hga : MemLp (fun x ↦ g x * a x) 2 (volume.restrict (Ω : Set _)) := by
    refine ((Lp.memLp a).norm.const_mul (max 0 C)).mono'
      (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable a)) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hgC : ‖g x‖ ≤ max 0 C :=
      (by simpa using hC x (subset_closure hx) : ‖g x‖ ≤ C).trans (le_max_right _ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hgC (norm_nonneg _)
  exact hga.integrable_mul (Lp.memLp bLp)

private theorem integrableOn_lp2_mul_inner {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : Continuous g)
    (a : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (G : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IntegrableOn (fun x ↦ a x * ⟪G x, g x⟫_ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hg.norm.continuousOn
  have h2 : MemLp (fun x ↦ ⟪G x, g x⟫_ℝ) 2 (volume.restrict (Ω : Set _)) := by
    refine ((Lp.memLp G).norm.const_mul (max 0 C)).mono'
      ((Lp.aestronglyMeasurable G).inner hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hgC : ‖g x‖ ≤ max 0 C :=
      (by simpa using hC x (subset_closure hx) : ‖g x‖ ≤ C).trans (le_max_right _ _)
    exact (norm_inner_le_norm (G x) (g x)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgC (norm_nonneg (G x)))
  exact (Lp.memLp a).integrable_mul h2

private theorem hodge_grad_commutator {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (V₁ : Fin n → W1p volume Ω 2) (v : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (∑ i : Fin n, smulW1p hΩ (hφ i) (V₁ i)) x, W1p.gradient v x⟫_ℝ =
      (∑ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (V₁ i) x, W1p.gradient (smulW1p hΩ (hφ i) v) x⟫_ℝ) +
      (∑ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (V₁ i) x * ⟪W1p.gradient v x, gradient (φ i) x⟫_ℝ) -
      (∑ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value v x * ⟪W1p.gradient (V₁ i) x, gradient (φ i) x⟫_ℝ) := by
  have hgφ_cont : ∀ i, Continuous (gradient (φ i)) := fun i ↦
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp ((hφ i).continuous_fderiv (by simp))
  have hgVt : W1p.gradient (∑ i : Fin n, smulW1p hΩ (hφ i) (V₁ i)) =
      ∑ i : Fin n, W1p.gradient (smulW1p hΩ (hφ i) (V₁ i)) := by
    simp only [← W1p.gradientL_apply, map_sum]
  have hsum_L : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (∑ i : Fin n, smulW1p hΩ (hφ i) (V₁ i)) x, W1p.gradient v x⟫_ℝ =
      ∑ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (smulW1p hΩ (hφ i) (V₁ i)) x, W1p.gradient v x⟫_ℝ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      L2.integrable_inner (W1p.gradient (smulW1p hΩ (hφ i) (V₁ i))) (W1p.gradient v)]
    refine integral_congr_ae ?_
    rw [hgVt]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i ↦ W1p.gradient (smulW1p hΩ (hφ i) (V₁ i)))] with x hx
    rw [hx, sum_inner]
  rw [hsum_L, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : IntegrableOn (fun x ↦
      ⟪W1p.gradient (V₁ i) x, W1p.gradient (smulW1p hΩ (hφ i) v) x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := L2.integrable_inner _ _
  have h2 : IntegrableOn (fun x ↦
      W1p.value (V₁ i) x * ⟪W1p.gradient v x, gradient (φ i) x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    integrableOn_lp2_mul_inner hΩ (hgφ_cont i) (W1p.value (V₁ i)) (W1p.gradient v)
  have h12 : IntegrableOn (fun x ↦
      ⟪W1p.gradient (V₁ i) x, W1p.gradient (smulW1p hΩ (hφ i) v) x⟫_ℝ +
      W1p.value (V₁ i) x * ⟪W1p.gradient v x, gradient (φ i) x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := h1.add h2
  have h3 : IntegrableOn (fun x ↦
      W1p.value v x * ⟪W1p.gradient (V₁ i) x, gradient (φ i) x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    integrableOn_lp2_mul_inner hΩ (hgφ_cont i) (W1p.value v) (W1p.gradient (V₁ i))
  rw [← integral_add h1 h2, ← integral_sub h12 h3]
  refine integral_congr_ae ?_
  filter_upwards [gradient_smulW1p_ae hΩ (hφ i) (V₁ i),
    gradient_smulW1p_ae hΩ (hφ i) v] with x hgu hgw
  rw [hgu, hgw, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (gradient (φ i) x) (W1p.gradient v x)]
  ring

private theorem hodge_frame_f_tot_ae {n k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (f : Fin n → Wkp volume Ω 2 k) (V : Fin n → Wkp volume Ω 2 (k + 1))
    (dV : Fin n → Fin n → Wkp volume Ω 2 k)
    (hdV : ∀ i m, (Wkp.value k (dV i m) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (Ω : Set _)] fun x ↦ ⟪W1p.gradient (Wkp.firstOrder k (V i)) x,
        EuclideanSpace.basisFun (Fin n) ℝ m⟫_ℝ)
    {φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hgφ_cd : ∀ i, ContDiff ℝ ∞ (gradient (φ i)))
    {w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw_cd : ∀ i j, ContDiff ℝ ∞ (w i j))
    (hdiv_w_cd : ∀ i j, ContDiff ℝ ∞ (divVec (w i j))) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let V₁ : Fin n → W1p volume Ω 2 := fun i ↦ Wkp.firstOrder k (V i)
    let f_tot : Wkp volume Ω 2 k :=
      (∑ i : Fin n, smulWkp hΩ k (hφ i) (f i)) -
      (∑ i : Fin n, ∑ m : Fin n,
        smulWkp hΩ k ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))) (dV i m)) -
      (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
        smulWkp hΩ k ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (dV j m)) -
      (∑ i : Fin n, ∑ j : Fin n,
        smulWkp hΩ k (hdiv_w_cd i j) (Wkp.lowerOrder k (V j)))
    (Wkp.value k f_tot : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] fun x ↦
      (∑ i : Fin n, φ i x * Wkp.value k (f i) x) -
      (∑ i : Fin n, ⟪W1p.gradient (V₁ i) x, gradient (φ i) x⟫_ℝ) -
      (∑ i : Fin n, ∑ j : Fin n, ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ) -
      (∑ i : Fin n, ∑ j : Fin n, divVec (w i j) x * W1p.value (V₁ j) x) := by
  intro b V₁ f_tot
  let T1 := Wkp.value k (∑ i : Fin n, smulWkp hΩ k (hφ i) (f i))
  let T2 := Wkp.value k (∑ i : Fin n, ∑ m : Fin n,
    smulWkp hΩ k ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))) (dV i m))
  let T3 := Wkp.value k (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
    smulWkp hΩ k ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (dV j m))
  let T4 := Wkp.value k (∑ i : Fin n, ∑ j : Fin n,
    smulWkp hΩ k (hdiv_w_cd i j) (Wkp.lowerOrder k (V j)))
  have hsub : Wkp.value k f_tot = ((T1 - T2) - T3) - T4 := by
    simp only [f_tot, T1, T2, T3, T4, ← Wkp.valueL_apply, map_sub]
  rw [hsub]
  filter_upwards [
    Lp.coeFn_sub ((T1 - T2) - T3) T4, Lp.coeFn_sub (T1 - T2) T3, Lp.coeFn_sub T1 T2,
    Wkp.value_finsetSum_ae k Finset.univ (fun i ↦ smulWkp hΩ k (hφ i) (f i)),
    Wkp.value_finsetSum_ae k Finset.univ (fun i ↦ ∑ m : Fin n,
      smulWkp hΩ k ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))) (dV i m)),
    ae_all_iff.mpr (fun i ↦ Wkp.value_finsetSum_ae k Finset.univ (fun m ↦
      smulWkp hΩ k ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))) (dV i m))),
    Wkp.value_finsetSum_ae k Finset.univ (fun i ↦ ∑ j : Fin n, ∑ m : Fin n,
      smulWkp hΩ k ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (dV j m)),
    ae_all_iff.mpr (fun i ↦ Wkp.value_finsetSum_ae k Finset.univ (fun j ↦ ∑ m : Fin n,
      smulWkp hΩ k ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (dV j m))),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦
      Wkp.value_finsetSum_ae k Finset.univ (fun m ↦
        smulWkp hΩ k ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (dV j m)))),
    Wkp.value_finsetSum_ae k Finset.univ (fun i ↦ ∑ j : Fin n,
      smulWkp hΩ k (hdiv_w_cd i j) (Wkp.lowerOrder k (V j))),
    ae_all_iff.mpr (fun i ↦ Wkp.value_finsetSum_ae k Finset.univ (fun j ↦
      smulWkp hΩ k (hdiv_w_cd i j) (Wkp.lowerOrder k (V j)))),
    ae_all_iff.mpr (fun i ↦ Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ
      hΩ.isCompact_closure (subset_univ _) k (hφ i).contDiffOn (f i)),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun m ↦
      Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) k
        ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))).contDiffOn (dV i m))),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦ ae_all_iff.mpr (fun m ↦
      Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) k
        ((hw_cd i j).inner ℝ (contDiff_const (c := b m))).contDiffOn (dV j m)))),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦
      Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) k
        (hdiv_w_cd i j).contDiffOn (Wkp.lowerOrder k (V j)))),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun m ↦ hdV i m))]
    with x hs1 hs2 hs3 hS1 hS2 hS2' hS3 hS3' hS3'' hS4 hS4' hm1 hm2 hm3 hm4 hd
  rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hs3, Pi.sub_apply, hS1, hS2, hS3, hS4]
  congr 1
  · congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ hm1 i
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hS2' i, ← b.sum_inner_mul_inner (W1p.gradient (V₁ i) x) (gradient (φ i) x)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hm2 i m, hd i m, real_inner_comm (b m) (gradient (φ i) x), mul_comm]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hS3' i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hS3'' i j, ← b.sum_inner_mul_inner (W1p.gradient (V₁ j) x) (w i j x)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hm3 i j m, hd j m, real_inner_comm (b m) (w i j x), mul_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS4' i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hm4 i j, ← Wkp.value_succ k (V j), ← Wkp.value_firstOrder k (V j)]

private theorem hodge_frame_G_tot_ae {n k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (V : Fin n → Wkp volume Ω 2 (k + 1))
    {φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hgφ_cd : ∀ i, ContDiff ℝ ∞ (gradient (φ i)))
    {w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw_cd : ∀ i j, ContDiff ℝ ∞ (w i j)) (m : Fin n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let V₁ : Fin n → W1p volume Ω 2 := fun i ↦ Wkp.firstOrder k (V i)
    let G_m : Wkp volume Ω 2 (k + 1) :=
      (∑ i : Fin n, smulWkp hΩ (k + 1) ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))) (V i)) -
      (∑ i : Fin n, ∑ j : Fin n,
        smulWkp hΩ (k + 1) ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (V j))
    (W1p.value (Wkp.firstOrder k G_m) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (Ω : Set _)] fun x ↦
      (∑ i : Fin n, ⟪gradient (φ i) x, b m⟫_ℝ * W1p.value (V₁ i) x) -
      (∑ i : Fin n, ∑ j : Fin n, ⟪w i j x, b m⟫_ℝ * W1p.value (V₁ j) x) := by
  intro b V₁ G_m
  rw [Wkp.value_firstOrder]
  let S1 := Wkp.value (k + 1)
    (∑ i : Fin n, smulWkp hΩ (k + 1) ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))) (V i))
  let S2 := Wkp.value (k + 1) (∑ i : Fin n, ∑ j : Fin n,
    smulWkp hΩ (k + 1) ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (V j))
  have hsub : Wkp.value (k + 1) G_m = S1 - S2 := by
    simp only [G_m, S1, S2, ← Wkp.valueL_apply, map_sub]
  rw [hsub]
  filter_upwards [Lp.coeFn_sub S1 S2,
    Wkp.value_finsetSum_ae (k + 1) Finset.univ (fun i ↦ smulWkp hΩ (k + 1)
      ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))) (V i)),
    Wkp.value_finsetSum_ae (k + 1) Finset.univ (fun i ↦ ∑ j : Fin n, smulWkp hΩ (k + 1)
      ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (V j)),
    ae_all_iff.mpr (fun i ↦ Wkp.value_finsetSum_ae (k + 1) Finset.univ (fun j ↦
      smulWkp hΩ (k + 1) ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (V j))),
    ae_all_iff.mpr (fun i ↦ Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ
      hΩ.isCompact_closure (subset_univ _) (k + 1)
      ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))).contDiffOn (V i)),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦
      Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) (k + 1)
        ((hw_cd i j).inner ℝ (contDiff_const (c := b m))).contDiffOn (V j)))]
    with x hs hS1 hS2 hS2' hm1 hm2
  rw [hs, Pi.sub_apply, hS1, hS2]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm1 i, ← Wkp.value_firstOrder k (V i)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS2' i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hm2 i j, ← Wkp.value_firstOrder k (V j)]

private theorem hodge_frame_rhs_eq {n k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (f : Fin n → Wkp volume Ω 2 k) (V₁ : Fin n → W1p volume Ω 2)
    (v : W1p volume Ω 2)
    {φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hgφ_cd : ∀ i, ContDiff ℝ ∞ (gradient (φ i)))
    {w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw_cd : ∀ i j, ContDiff ℝ ∞ (w i j))
    (hdiv_w_cd : ∀ i j, ContDiff ℝ ∞ (divVec (w i j)))
    (f_tot : Wkp volume Ω 2 k) (G_tot : Fin n → Wkp volume Ω 2 (k + 1))
    (hf_tot_ae : (Wkp.value k f_tot : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (Ω : Set _)] fun x ↦
      (∑ i : Fin n, φ i x * Wkp.value k (f i) x) -
      (∑ i : Fin n, ⟪W1p.gradient (V₁ i) x, gradient (φ i) x⟫_ℝ) -
      (∑ i : Fin n, ∑ j : Fin n, ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ) -
      (∑ i : Fin n, ∑ j : Fin n, divVec (w i j) x * W1p.value (V₁ j) x))
    (hG_tot_ae : ∀ m : Fin n, (W1p.value (Wkp.firstOrder k (G_tot m)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] fun x ↦
      (∑ i : Fin n, ⟪gradient (φ i) x, EuclideanSpace.basisFun (Fin n) ℝ m⟫_ℝ *
        W1p.value (V₁ i) x) -
      (∑ i : Fin n, ∑ j : Fin n, ⟪w i j x, EuclideanSpace.basisFun (Fin n) ℝ m⟫_ℝ *
        W1p.value (V₁ j) x)) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let W : Fin n → W1p volume Ω 2 := fun i ↦ smulW1p hΩ (hφ i) v
    (∫ x in (Ω : Set _), Wkp.value k f_tot x * W1p.value v x) +
      ∑ m : Fin n, ∫ x in (Ω : Set _),
        W1p.value (Wkp.firstOrder k (G_tot m)) x * ⟪W1p.gradient v x, b m⟫_ℝ =
      (∑ i : Fin n, ∫ x in (Ω : Set _), Wkp.value k (f i) x * W1p.value (W i) x) -
      (∑ i : Fin n, ∑ j : Fin n, ∫ x in (Ω : Set _),
        (W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ +
          W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ +
          W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x)) +
      (∑ i : Fin n, ∫ x in (Ω : Set _),
        W1p.value (V₁ i) x * ⟪W1p.gradient v x, gradient (φ i) x⟫_ℝ) -
      (∑ i : Fin n, ∫ x in (Ω : Set _),
        W1p.value v x * ⟪W1p.gradient (V₁ i) x, gradient (φ i) x⟫_ℝ) := by
  intro b W
  have hint_f : IntegrableOn (fun x ↦ Wkp.value k f_tot x * W1p.value v x) (Ω : Set _) :=
    (Lp.memLp (Wkp.value k f_tot)).integrable_mul (Lp.memLp (W1p.value v))
  have hint_G : ∀ m : Fin n, IntegrableOn
      (fun x ↦ W1p.value (Wkp.firstOrder k (G_tot m)) x * ⟪W1p.gradient v x, b m⟫_ℝ)
      (Ω : Set _) := fun m ↦
    (Lp.memLp (W1p.value (Wkp.firstOrder k (G_tot m)))).integrable_mul
      ((Lp.memLp (W1p.gradient v)).inner_const (b m))
  have hint_1 : ∀ i, IntegrableOn (fun x ↦ Wkp.value k (f i) x * W1p.value (W i) x)
      (Ω : Set _) := fun i ↦
    (Lp.memLp (Wkp.value k (f i))).integrable_mul (Lp.memLp (W1p.value (W i)))
  have hint_2 : ∀ i j, IntegrableOn (fun x ↦
      W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ +
      W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ +
      W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x) (Ω : Set _) := fun i j ↦
    ((integrableOn_lp2_mul_inner hΩ (hw_cd i j).continuous (W1p.value (V₁ j))
        (W1p.gradient v)).add
      (integrableOn_lp2_mul_inner hΩ (hw_cd i j).continuous (W1p.value v)
        (W1p.gradient (V₁ j)))).add
      ((integrableOn_mul_lp2 hΩ (hdiv_w_cd i j).continuous (W1p.value (V₁ j))
        (W1p.value v)).congr (Eventually.of_forall fun x ↦ by ring))
  have hint_3 : ∀ i, IntegrableOn (fun x ↦
      W1p.value (V₁ i) x * ⟪W1p.gradient v x, gradient (φ i) x⟫_ℝ) (Ω : Set _) := fun i ↦
    integrableOn_lp2_mul_inner hΩ (hgφ_cd i).continuous (W1p.value (V₁ i)) (W1p.gradient v)
  have hint_4 : ∀ i, IntegrableOn (fun x ↦
      W1p.value v x * ⟪W1p.gradient (V₁ i) x, gradient (φ i) x⟫_ℝ) (Ω : Set _) := fun i ↦
    integrableOn_lp2_mul_inner hΩ (hgφ_cd i).continuous (W1p.value v) (W1p.gradient (V₁ i))
  have hi1 : IntegrableOn (fun x ↦ ∑ i : Fin n, Wkp.value k (f i) x * W1p.value (W i) x)
      (Ω : Set _) := integrable_finsetSum Finset.univ fun i _ ↦ hint_1 i
  have hi2 : IntegrableOn (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        (W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ +
          W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ +
          W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x)) (Ω : Set _) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_2 i j
  have hi3 : IntegrableOn (fun x ↦ ∑ i : Fin n,
      W1p.value (V₁ i) x * ⟪W1p.gradient v x, gradient (φ i) x⟫_ℝ) (Ω : Set _) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_3 i
  have hi4 : IntegrableOn (fun x ↦ ∑ i : Fin n,
      W1p.value v x * ⟪W1p.gradient (V₁ i) x, gradient (φ i) x⟫_ℝ) (Ω : Set _) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_4 i
  have hi12 : IntegrableOn (fun x ↦
        (∑ i : Fin n, Wkp.value k (f i) x * W1p.value (W i) x) -
        ∑ i : Fin n, ∑ j : Fin n,
          (W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ +
            W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ +
            W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x)) (Ω : Set _) :=
    hi1.sub hi2
  have hi123 : IntegrableOn (fun x ↦
        ((∑ i : Fin n, Wkp.value k (f i) x * W1p.value (W i) x) -
          ∑ i : Fin n, ∑ j : Fin n,
            (W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ +
              W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ +
              W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x)) +
        ∑ i : Fin n, W1p.value (V₁ i) x * ⟪W1p.gradient v x, gradient (φ i) x⟫_ℝ) (Ω : Set _) :=
    hi12.add hi3
  have h2_sum : (∑ i : Fin n, ∑ j : Fin n, ∫ x in (Ω : Set _),
        (W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ +
          W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ +
          W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x)) =
      ∫ x in (Ω : Set _), ∑ i : Fin n, ∑ j : Fin n,
        (W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ +
          W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ +
          W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x) := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_2 i j)]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_2 i j).symm
  rw [← integral_finsetSum Finset.univ fun m _ ↦ hint_G m,
    ← integral_add hint_f (integrable_finsetSum Finset.univ fun m _ ↦ hint_G m),
    ← integral_finsetSum Finset.univ fun i _ ↦ hint_1 i, h2_sum,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint_3 i,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint_4 i,
    ← integral_sub hi1 hi2, ← integral_add hi12 hi3, ← integral_sub hi123 hi4]
  refine integral_congr_ae ?_
  filter_upwards [hf_tot_ae, ae_all_iff.mpr hG_tot_ae,
    ae_all_iff.mpr fun i ↦ value_smulW1p_ae hΩ (hφ i) v] with x hfx hGx hWx
  rw [hfx]
  have hGsum : ∑ m : Fin n, W1p.value (Wkp.firstOrder k (G_tot m)) x *
      ⟪W1p.gradient v x, b m⟫_ℝ =
      (∑ i : Fin n, W1p.value (V₁ i) x * ⟪W1p.gradient v x, gradient (φ i) x⟫_ℝ) -
      (∑ i : Fin n, ∑ j : Fin n,
        W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ) := by
    have hstep1 : ∑ m : Fin n, W1p.value (Wkp.firstOrder k (G_tot m)) x *
        ⟪W1p.gradient v x, b m⟫_ℝ =
        (∑ m : Fin n, (∑ i : Fin n, ⟪gradient (φ i) x, b m⟫_ℝ * W1p.value (V₁ i) x) *
          ⟪W1p.gradient v x, b m⟫_ℝ) -
        (∑ m : Fin n, (∑ i : Fin n, ∑ j : Fin n,
          ⟪w i j x, b m⟫_ℝ * W1p.value (V₁ j) x) * ⟪W1p.gradient v x, b m⟫_ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hGx m, sub_mul]
    rw [hstep1]
    congr 1
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← b.sum_inner_mul_inner (W1p.gradient v x) (gradient (φ i) x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [real_inner_comm (b m) (gradient (φ i) x)]; ring
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← b.sum_inner_mul_inner (W1p.gradient v x) (w i j x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [real_inner_comm (b m) (w i j x)]; ring
  rw [hGsum]
  have hW_sub : ∑ i : Fin n, Wkp.value k (f i) x * W1p.value (W i) x =
      ∑ i : Fin n, φ i x * Wkp.value k (f i) x * W1p.value v x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hWx i]; ring
  rw [hW_sub]
  simp only [sub_mul, Finset.sum_mul, Finset.sum_add_distrib]
  have hlast : (∑ i : Fin n, ∑ j : Fin n,
      divVec (w i j) x * W1p.value (V₁ j) x * W1p.value v x) =
      ∑ i : Fin n, ∑ j : Fin n,
        W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmid1 : (∑ i : Fin n, ⟪W1p.gradient (V₁ i) x, gradient (φ i) x⟫_ℝ * W1p.value v x) =
      ∑ i : Fin n, W1p.value v x * ⟪W1p.gradient (V₁ i) x, gradient (φ i) x⟫_ℝ :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmid2 : (∑ i : Fin n, ∑ j : Fin n,
      ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ * W1p.value v x) =
      ∑ i : Fin n, ∑ j : Fin n,
        W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlast, hmid1, hmid2]
  ring

/-- Lift a single moving-frame component `∑_i (ζ M_{i α}) • V₁_i` to `W^{k+2,2}(Ω)`. -/
private theorem exists_wkp_frameComponent {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {k : ℕ} (f : Fin n → Wkp volume Ω 2 k) (V : Fin n → Wkp volume Ω 2 (k + 1))
    (hsol : IsHodgeWeakSol hn hΩ ρ (fun i ↦ Wkp.value k (f i))
      (fun i ↦ Wkp.firstOrder k (V i)))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {M : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : ∀ i α, ContDiff ℝ ∞ (M i α))
    (hM_col : ∀ x ∈ tsupport ζ, ∀ α β,
      ∑ i : Fin n, M i α x * M i β x = if α = β then 1 else 0)
    (hM_norm : ∀ x ∈ frontier (Ω : Set _) ∩ tsupport ζ, ∀ i,
      M i ⟨0, by omega⟩ x = ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ)
    (α : Fin n) :
    ∃ Uα : Wkp volume Ω 2 (k + 2),
      Wkp.firstOrder (k + 1) Uα =
        ∑ i : Fin n, smulW1p hΩ (hζ.mul (hM i α)) (Wkp.firstOrder k (V i)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i0 : Fin n := ⟨0, by omega⟩
  let V₁ : Fin n → W1p volume Ω 2 := fun i ↦ Wkp.firstOrder k (V i)
  have hgrad_ρ_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  let Hρ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i j x ↦ ⟪fderiv ℝ (gradient ρ) x (b j), b i⟫_ℝ
  have hHρ_cd : ∀ i j, ContDiff ℝ ∞ (Hρ i j) := fun i j ↦
    ((hgrad_ρ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).inner ℝ contDiff_const
  choose dV hdV using fun (i m : Fin n) ↦ exists_wkp_partialDeriv k (V i) m
  let φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ ζ x * M i α x
  have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := fun i ↦ hζ.mul (hM i α)
  have hgφ_cd : ∀ i, ContDiff ℝ ∞ (gradient (φ i)) := fun i ↦
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp ((hφ i).fderiv_right (m := ∞) (by simp))
  let w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i j x ↦ (Hρ i j x * φ i x) • gradient ρ x
  have hw_cd : ∀ i j, ContDiff ℝ ∞ (w i j) := fun i j ↦
    ((hHρ_cd i j).mul (hφ i)).smul hgrad_ρ_cd
  have hdiv_w_cd : ∀ i j, ContDiff ℝ ∞ (divVec (w i j)) := fun i j ↦ by
    have heq : divVec (w i j) = fun x ↦ ∑ m : Fin n, ⟪fderiv ℝ (w i j) x (b m), b m⟫_ℝ :=
      funext (divVec_eq_sum_orthonormalBasis b (w i j))
    rw [heq]
    refine ContDiff.sum fun m _ ↦ ?_
    exact (((hw_cd i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).inner ℝ
      contDiff_const
  let Vt : W1p volume Ω 2 := ∑ i : Fin n, smulW1p hΩ (hφ i) (V₁ i)
  let f_tot : Wkp volume Ω 2 k :=
    (∑ i : Fin n, smulWkp hΩ k (hφ i) (f i)) -
    (∑ i : Fin n, ∑ m : Fin n,
      smulWkp hΩ k ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))) (dV i m)) -
    (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
      smulWkp hΩ k ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (dV j m)) -
    (∑ i : Fin n, ∑ j : Fin n,
      smulWkp hΩ k (hdiv_w_cd i j) (Wkp.lowerOrder k (V j)))
  let G_tot : Fin n → Wkp volume Ω 2 (k + 1) := fun m ↦
    (∑ i : Fin n, smulWkp hΩ (k + 1) ((hgφ_cd i).inner ℝ (contDiff_const (c := b m))) (V i)) -
    (∑ i : Fin n, ∑ j : Fin n,
      smulWkp hΩ (k + 1) ((hw_cd i j).inner ℝ (contDiff_const (c := b m))) (V j))
  have hf_tot_ae := hodge_frame_f_tot_ae hΩ f V dV hdV hφ hgφ_cd hw_cd hdiv_w_cd
  have hG_tot_ae := fun m ↦ hodge_frame_G_tot_ae hΩ V hgφ_cd hw_cd m
  have hsol_α : IsDomainDivSol Ω (decide (α = i0)) (Wkp.value k f_tot)
      (fun m ↦ Wkp.firstOrder k (G_tot m)) Vt := by
    refine (isDomainDivSol_iff).mpr ⟨?_, ?_⟩
    · intro hα_dec
      have hα0 : α = i0 := of_decide_eq_true hα_dec
      rw [mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero hn hΩ]
      refine Lp.ext ?_
      have htr_sum : smoothDomainTrace hn hΩ Vt =
          ∑ i : Fin n, smoothDomainTrace hn hΩ (smulW1p hΩ (hφ i) (V₁ i)) := by
        simp only [Vt, map_sum]
      rw [htr_sum]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          (fun i ↦ smoothDomainTrace hn hΩ (smulW1p hΩ (hφ i) (V₁ i))),
        ae_all_iff.mpr (fun i ↦ smoothDomainTrace_smulW1p_ae hn hΩ (hφ i) (V₁ i)),
        Lp.coeFn_zero ℝ 2 (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
        hsol.1] with x h1 h2 h0 hxfr htan
      rw [h1, h0, Pi.zero_apply]
      by_cases hxts : x ∈ tsupport ζ
      · have heq : ∑ i : Fin n, smoothDomainTrace hn hΩ (smulW1p hΩ (hφ i) (V₁ i)) x =
            ζ x * ∑ i : Fin n, ⟪gradient ρ x, b i⟫_ℝ * smoothDomainTrace hn hΩ (V₁ i) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hM0 : M i i0 x = ⟪gradient ρ x, b i⟫_ℝ := hM_norm x ⟨hxfr, hxts⟩ i
          rw [h2 i]
          simp only [φ, hα0, hM0]
          ring
        rw [heq, htan, mul_zero]
      · have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hxts
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [h2 i]; simp [φ, hζ0]
    · intro v hv_dir
      let W : Fin n → W1p volume Ω 2 := fun i ↦ smulW1p hΩ (hφ i) v
      have hW_tan : IsTanVec hn hΩ ρ W := by
        by_cases hα0 : α = i0
        · have hv0 : smoothDomainTrace hn hΩ v = 0 :=
            (mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero hn hΩ v).mp
              (hv_dir (decide_eq_true hα0))
          filter_upwards [ae_all_iff.mpr (fun i ↦
              smoothDomainTrace_smulW1p_ae hn hΩ (hφ i) v),
            Lp.coeFn_zero ℝ 2
              (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x h1 h0
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [h1 i, hv0, h0, Pi.zero_apply, mul_zero, mul_zero]
        · filter_upwards [ae_all_iff.mpr (fun i ↦
              smoothDomainTrace_smulW1p_ae hn hΩ (hφ i) v),
            ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))] with x h1 hxfr
          by_cases hxts : x ∈ tsupport ζ
          · have heq : ∑ i : Fin n, ⟪gradient ρ x, b i⟫_ℝ * smoothDomainTrace hn hΩ (W i) x =
                (ζ x * ∑ i : Fin n, M i i0 x * M i α x) * smoothDomainTrace hn hΩ v x := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hM0 : M i i0 x = ⟪gradient ρ x, b i⟫_ℝ := hM_norm x ⟨hxfr, hxts⟩ i
              rw [h1 i]
              simp only [φ, ← hM0]
              ring
            rw [heq, hM_col x hxts i0 α, ite_eq_right (Ne.symm hα0), mul_zero, zero_mul]
          · have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hxts
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [h1 i]; simp [φ, hζ0]
      have hweak := hsol.2 W hW_tan
      have hbd_ibp : ∀ i j : Fin n,
          ∫ x, Hρ i j x * smoothDomainTrace hn hΩ (V₁ j) x * smoothDomainTrace hn hΩ (W i) x
            ∂(surfaceMeasure (Ω : Set _)) =
          -(∫ x in (Ω : Set _),
            (W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ +
              W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ +
              W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x)) := fun i j ↦ by
        have hibp := ibp_w1p_mul_contDiff hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
          ((hw_cd i j).of_le (by simp)) (V₁ j) v
        rw [hibp, neg_neg]
        refine integral_congr_ae ?_
        filter_upwards [smoothDomainTrace_smulW1p_ae hn hΩ (hφ i) v,
          ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))] with x h1 hxfr
        rw [h1]
        simp only [w, real_inner_smul_left, real_inner_self_eq_norm_sq, hρ_norm x hxfr,
          one_pow, mul_one]
        ring
      have hsum_VW : (∑ i : Fin n,
            ∫ x in (Ω : Set _), ⟪W1p.gradient (V₁ i) x, W1p.gradient (W i) x⟫_ℝ) =
          (∑ i : Fin n, ∫ x in (Ω : Set _), Wkp.value k (f i) x * W1p.value (W i) x) -
          ∑ i : Fin n, ∑ j : Fin n, ∫ x in (Ω : Set _),
            (W1p.value (V₁ j) x * ⟪W1p.gradient v x, w i j x⟫_ℝ +
              W1p.value v x * ⟪W1p.gradient (V₁ j) x, w i j x⟫_ℝ +
              W1p.value (V₁ j) x * W1p.value v x * divVec (w i j) x) := by
        unfold hodgeForm at hweak
        have hsub : (∑ i : Fin n, ∫ x in (Ω : Set _),
              ⟪W1p.gradient (V₁ i) x, W1p.gradient (W i) x⟫_ℝ) =
            (∑ i : Fin n, ∫ x in (Ω : Set _), Wkp.value k (f i) x * W1p.value (W i) x) +
            ∑ i : Fin n, ∑ j : Fin n, ∫ x, Hρ i j x *
              smoothDomainTrace hn hΩ (V₁ j) x * smoothDomainTrace hn hΩ (W i) x
              ∂(surfaceMeasure (Ω : Set _)) := by
          linarith [hweak]
        rw [hsub]
        simp_rw [hbd_ibp, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      have hL_diff := hodge_grad_commutator hΩ hφ V₁ v
      have hRHS_eq := hodge_frame_rhs_eq hΩ f V₁ v hφ hgφ_cd hw_cd hdiv_w_cd
        f_tot G_tot hf_tot_ae hG_tot_ae
      rw [hL_diff, hsum_VW, hRHS_eq]
  exact exists_wkp_of_isDomainDivSol hn hΩ (decide (α = i0)) k f_tot G_tot Vt hsol_α

/-- **Unified Local Moving-Frame Lift**: given `V : Fin n → W^{k+1,2}(Ω)` solving `IsHodgeWeakSol`
with RHS `f : Fin n → W^{k,2}(Ω)`, and a smooth cutoff `ζ` together with a globally smooth matrix
`M : Fin n → Fin n → ℝⁿ → ℝ` that is orthogonal on `tsupport ζ` and satisfies
`M i 0 x = ⟨∇ρ x, b_i⟩` on `frontier Ω ∩ tsupport ζ`, every cutoff component `ζ • V_j` lifts to
`W^{k+2,2}(Ω)`. -/
private theorem exists_wkp_cutoff_of_movingFrame {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {k : ℕ} (f : Fin n → Wkp volume Ω 2 k) (V : Fin n → Wkp volume Ω 2 (k + 1))
    (hsol : IsHodgeWeakSol hn hΩ ρ (fun i ↦ Wkp.value k (f i))
      (fun i ↦ Wkp.firstOrder k (V i)))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {M : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : ∀ i α, ContDiff ℝ ∞ (M i α))
    (hM_col : ∀ x ∈ tsupport ζ, ∀ α β,
      ∑ i : Fin n, M i α x * M i β x = if α = β then 1 else 0)
    (hM_row : ∀ x ∈ tsupport ζ, ∀ i j,
      ∑ α : Fin n, M i α x * M j α x = if i = j then 1 else 0)
    (hM_norm : ∀ x ∈ frontier (Ω : Set _) ∩ tsupport ζ, ∀ i,
      M i ⟨0, by omega⟩ x = ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) :
    ∃ U : Fin n → Wkp volume Ω 2 (k + 2), ∀ j : Fin n,
      Wkp.firstOrder (k + 1) (U j) = smulW1p hΩ hζ (Wkp.firstOrder k (V j)) := by
  let V₁ : Fin n → W1p volume Ω 2 := fun i ↦ Wkp.firstOrder k (V i)
  choose Uα hUα using fun α : Fin n ↦
    exists_wkp_frameComponent hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm f V hsol hζ hM hM_col hM_norm α
  -- Rotate back: `ζ • V_j = ∑_α M_{j α} • U_α ∈ W^{k+2,2}(Ω)`.
  refine ⟨fun j ↦ ∑ α : Fin n, smulWkp hΩ (k + 2) (hM j α) (Uα α), fun j ↦ ?_⟩
  refine W1p.ext_value (Lp.ext ?_)
  rw [Wkp.value_firstOrder]
  filter_upwards [Wkp.value_finsetSum_ae (k + 2) Finset.univ
      (fun α ↦ smulWkp hΩ (k + 2) (hM j α) (Uα α)),
    ae_all_iff.mpr (fun α ↦ Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure
      (subset_univ _) (k + 2) (hM j α).contDiffOn (Uα α)),
    ae_all_iff.mpr (fun α ↦ Lp.coeFn_fun_finsetSum Finset.univ
      (fun i ↦ W1p.value (smulW1p hΩ (hζ.mul (hM i α)) (V₁ i)))),
    ae_all_iff.mpr (fun α ↦ ae_all_iff.mpr (fun i ↦
      value_smulW1p_ae hΩ (hζ.mul (hM i α)) (V₁ i))),
    value_smulW1p_ae hΩ hζ (V₁ j)] with x h1 h2 h3 h4 h5
  rw [h1, h5]
  have hterm : ∀ α : Fin n,
      Wkp.value (k + 2) (smulWkp hΩ (k + 2) (hM j α) (Uα α)) x =
        M j α x * ∑ i : Fin n, (ζ x * M i α x) * W1p.value (V₁ i) x := fun α ↦ by
    rw [h2 α, ← Wkp.value_firstOrder (k + 1) (Uα α), hUα α]
    have hval_sum : W1p.value (∑ i : Fin n, smulW1p hΩ (hζ.mul (hM i α)) (V₁ i)) =
        ∑ i : Fin n, W1p.value (smulW1p hΩ (hζ.mul (hM i α)) (V₁ i)) := by
      simp only [← W1p.valueL_apply, map_sum]
    rw [hval_sum, h3 α]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ h4 α i
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  by_cases hxts : x ∈ tsupport ζ
  · have hrow : ∀ i : Fin n,
        ∑ α : Fin n, M j α x * (ζ x * M i α x * W1p.value (V₁ i) x) =
          (if j = i then 1 else 0) * (ζ x * W1p.value (V₁ i) x) := fun i ↦ by
      rw [← hM_row x hxts j i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    simp_rw [hrow, ite_mul, one_mul, zero_mul]
    simp
  · have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hxts
    simp [hζ0]

/-! ### Section 4: Global finite moving-frame partition of unity and all-order bootstrap -/

/-- One-step regularity lift for `IsHodgeWeakSol`: if `V : Fin n → W^{k+1,2}(Ω)` solves
`IsHodgeWeakSol` with `f : Fin n → W^{k,2}(Ω)`, then `V` lifts to `W^{k+2,2}(Ω)`. -/
private theorem exists_wkp_succ_of_isHodgeWeakSol {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {k : ℕ} (f : Fin n → Wkp volume Ω 2 k) (V : Fin n → Wkp volume Ω 2 (k + 1))
    (hsol : IsHodgeWeakSol hn hΩ ρ (fun i ↦ Wkp.value k (f i))
      (fun i ↦ Wkp.firstOrder k (V i))) :
    ∃ U : Fin n → Wkp volume Ω 2 (k + 2), ∀ j : Fin n,
      Wkp.firstOrder (k + 1) (U j) = Wkp.firstOrder k (V j) := by
  have hfr_cpt : IsCompact (frontier (Ω : Set _)) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Cover `frontier Ω` by finitely many local moving-frame neighborhoods `U_x`.
  have hcov : ∀ x ∈ frontier (Ω : Set _),
      ∃ (Ux : Set (EuclideanSpace ℝ (Fin n)))
        (Qx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen Ux ∧ x ∈ Ux ∧
        (∀ i α, ContDiffOn ℝ ∞ (Qx i α) Ux) ∧
        (∀ y ∈ Ux, ∀ α β, ∑ i : Fin n, Qx i α y * Qx i β y = if α = β then 1 else 0) ∧
        (∀ y ∈ Ux, ∀ i j, ∑ α : Fin n, Qx i α y * Qx j α y = if i = j then 1 else 0) ∧
        (∀ y ∈ frontier (Ω : Set _) ∩ Ux, ∀ i,
          Qx i ⟨0, by omega⟩ y = ⟪gradient ρ y, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) :=
    fun x hx ↦ exists_localMovingFrame hn hρ_cd hρ_norm hx
  choose Ux Qx hUx_open hUx_mem hQx_cd hQx_col hQx_row hQx_norm using hcov
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover
    (fun x : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦ Ux x.1 x.2)
    (fun x ↦ hUx_open x.1 x.2)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hUx_mem y hy⟩)
  -- Index set `Option {x // x ∈ t}`: `none` is the interior `Ω`, `some x` is `Ux x`.
  let ι := Option {x // x ∈ t}
  let U : ι → Set (EuclideanSpace ℝ (Fin n)) := fun
    | none => (Ω : Set _)
    | some x => Ux x.1.1 x.1.2
  have hU_open : ∀ r : ι, IsOpen (U r) := by
    rintro (_ | x)
    · exact Ω.isOpen
    · exact hUx_open x.1.1 x.1.2
  have hcl_cov : closure (Ω : Set _) ⊆ ⋃ r : ι, U r := by
    intro y hy
    by_cases hyΩ : y ∈ (Ω : Set _)
    · exact mem_iUnion.mpr ⟨none, hyΩ⟩
    · have hyfr : y ∈ frontier (Ω : Set _) := ⟨hy, by rwa [Ω.isOpen.interior_eq]⟩
      obtain ⟨x, hxt, hyUx⟩ := mem_iUnion₂.mp (ht hyfr)
      exact mem_iUnion.mpr ⟨some ⟨x, hxt⟩, hyUx⟩
  obtain ⟨ζ, hζ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    isClosed_closure U hU_open hcl_cov
  -- Lift each partition piece `ζ r • V_j` to `W^{k+2,2}(Ω)`.
  have hpiece : ∀ r : ι, ∃ Ur : Fin n → Wkp volume Ω 2 (k + 2), ∀ j : Fin n,
      Wkp.firstOrder (k + 1) (Ur j) =
        smulW1p hΩ (ζ r).contMDiff.contDiff (Wkp.firstOrder k (V j)) := by
    rintro (_ | x)
    · -- Interior piece `tsupport (ζ none) ⊆ Ω`: constant identity frame!
      let M₀ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun i α _ ↦ if i = α then 1 else 0
      refine exists_wkp_cutoff_of_movingFrame hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm f V hsol
        (ζ none).contMDiff.contDiff (M := M₀)
        (fun i α ↦ contDiff_const (c := if i = α then 1 else 0)) ?_ ?_ ?_
      · intro y _ α β
        simp [M₀, eq_comm]
      · intro y _ i j
        simp [M₀]
      · intro y hy
        exfalso
        exact hy.1.2 (Ω.isOpen.interior_eq.symm ▸ hζ none hy.2)
    · -- Boundary piece `tsupport (ζ (some x)) ⊆ Ux x`: cut off `Qx` smoothly to `ℝⁿ`!
      let V2 : Bool → Set (EuclideanSpace ℝ (Fin n)) := fun
        | true => Ux x.1.1 x.1.2
        | false => (tsupport (ζ (some x)))ᶜ
      have hV2_open : ∀ s, IsOpen (V2 s) := by
        rintro (_ | _)
        · exact (isClosed_tsupport _).isOpen_compl
        · exact hUx_open x.1.1 x.1.2
      have hV2_cov : (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ s, V2 s := fun y _ ↦ by
        by_cases hy : y ∈ tsupport (ζ (some x))
        · exact mem_iUnion.mpr ⟨true, hζ (some x) hy⟩
        · exact mem_iUnion.mpr ⟨false, hy⟩
      obtain ⟨η, hη⟩ := SmoothPartitionOfUnity.exists_isSubordinate
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) isClosed_univ V2 hV2_open hV2_cov
      have hη_one : ∀ y ∈ tsupport (ζ (some x)), η true y = 1 := fun y hy ↦ by
        have hsum := η.sum_eq_one (mem_univ y)
        rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hsum
        have hf0 : η false y = 0 := by
          by_contra hne
          exact hη false (subset_tsupport _ hne) hy
        linarith
      let M : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun i α y ↦ @ite _ (y ∈ Ux x.1.1 x.1.2) (Classical.propDecidable _)
          (η true y * Qx x.1.1 x.1.2 i α y) 0
      have hM_cd : ∀ i α, ContDiff ℝ ∞ (M i α) := fun i α ↦ by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ Ux x.1.1 x.1.2
        · have hev : M i α =ᶠ[𝓝 y] fun z ↦ η true z * Qx x.1.1 x.1.2 i α z :=
            Filter.mem_of_superset ((hUx_open x.1.1 x.1.2).mem_nhds hy) fun z hz ↦ by
              dsimp only [M]
              exact ite_eq_left hz
          exact (((η true).contMDiff.contDiff.contDiffAt).mul
            ((hQx_cd x.1.1 x.1.2 i α).contDiffAt
              ((hUx_open x.1.1 x.1.2).mem_nhds hy))).congr_of_eventuallyEq hev
        · have hy_nt : y ∉ tsupport (η true) := fun hmem ↦ hy (hη true hmem)
          have hev : M i α =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
            Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hy_nt) fun z hz ↦ by
              have h0 : η true z = 0 := image_eq_zero_of_notMem_tsupport hz
              change M i α z = 0
              dsimp only [M]
              by_cases hzU : z ∈ Ux x.1.1 x.1.2
              · rw [ite_eq_left hzU, h0, zero_mul]
              · exact ite_eq_right hzU
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hM_eq : ∀ y ∈ tsupport (ζ (some x)), ∀ i α,
          M i α y = Qx x.1.1 x.1.2 i α y := fun y hy i α ↦ by
        have hyU : y ∈ Ux x.1.1 x.1.2 := hζ (some x) hy
        dsimp only [M]
        rw [ite_eq_left hyU, hη_one y hy, one_mul]
      refine exists_wkp_cutoff_of_movingFrame hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm f V hsol
        (ζ (some x)).contMDiff.contDiff hM_cd ?_ ?_ ?_
      · intro y hy α β
        simp_rw [hM_eq y hy]
        exact hQx_col x.1.1 x.1.2 y (hζ (some x) hy) α β
      · intro y hy i j
        simp_rw [hM_eq y hy]
        exact hQx_row x.1.1 x.1.2 y (hζ (some x) hy) i j
      · intro y hy i
        rw [hM_eq y hy.2]
        exact hQx_norm x.1.1 x.1.2 y ⟨hy.1, hζ (some x) hy.2⟩ i
  choose Ur hUr using hpiece
  -- Sum over the finite partition of unity `ζ`.
  refine ⟨fun j ↦ ∑ r : ι, Ur r j, fun j ↦ W1p.ext_value (Lp.ext ?_)⟩
  rw [Wkp.value_firstOrder]
  filter_upwards [Wkp.value_finsetSum_ae (k + 2) Finset.univ (fun r ↦ Ur r j),
    ae_all_iff.mpr (fun r ↦ value_smulW1p_ae hΩ (ζ r).contMDiff.contDiff (Wkp.firstOrder k (V j))),
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
  rw [h1]
  have hsum_eq : ∑ r : ι, Wkp.value (k + 2) (Ur r j) x =
      (∑ r : ι, ζ r x) * W1p.value (Wkp.firstOrder k (V j)) x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Wkp.value_firstOrder (k + 1) (Ur r j), hUr r j, h2 r]
  have hsum1 : ∑ r : ι, ζ r x = 1 := by
    have h := ζ.sum_eq_one (subset_closure hxΩ)
    rwa [finsum_eq_sum_of_fintype] at h
  rw [hsum_eq, hsum1, one_mul]

/-- **All-order elliptic regularity for the tangential Hodge Laplacian on smooth bounded domains**:
for every `k : ℕ`, if `f : Fin n → W^{k,2}(Ω)` and `V : Fin n → W^{1,2}(Ω)` satisfies
`IsHodgeWeakSol`, then each component `V_j` lifts to `W^{k+2,2}(Ω)`. -/
theorem exists_wkp_of_isHodgeWeakSol {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∀ (k : ℕ) (f : Fin n → Wkp volume Ω 2 k) (V : Fin n → W1p volume Ω 2),
      IsHodgeWeakSol hn hΩ ρ (fun i ↦ Wkp.value k (f i)) V →
      ∃ U : Fin n → Wkp volume Ω 2 (k + 2), ∀ j : Fin n,
        Wkp.firstOrder (k + 1) (U j) = V j := by
  intro k
  induction k with
  | zero =>
    intro f V hsol
    let V1 : Fin n → Wkp volume Ω 2 1 := V
    have hV1 : (fun i ↦ Wkp.firstOrder 0 (V1 i)) = V := funext fun i ↦ Wkp.firstOrder_zero (V1 i)
    have hsol' : IsHodgeWeakSol hn hΩ ρ (fun i ↦ Wkp.value 0 (f i))
        (fun i ↦ Wkp.firstOrder 0 (V1 i)) := by rwa [hV1]
    obtain ⟨U, hU⟩ := exists_wkp_succ_of_isHodgeWeakSol hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm f V1
      hsol'
    exact ⟨U, fun j ↦ (hU j).trans (Wkp.firstOrder_zero (V1 j))⟩
  | succ k ih =>
    intro f V hsol
    have hsol_low : IsHodgeWeakSol hn hΩ ρ (fun i ↦ Wkp.value k (Wkp.lowerOrder k (f i))) V := by
      simpa only [← Wkp.value_succ] using hsol
    obtain ⟨Vprev, hVprev⟩ := ih (fun i ↦ Wkp.lowerOrder k (f i)) V hsol_low
    have hsol' : IsHodgeWeakSol hn hΩ ρ (fun i ↦ Wkp.value (k + 1) (f i))
        (fun i ↦ Wkp.firstOrder (k + 1) (Vprev i)) := by
      rwa [show (fun i ↦ Wkp.firstOrder (k + 1) (Vprev i)) = V from funext hVprev]
    obtain ⟨U, hU⟩ := exists_wkp_succ_of_isHodgeWeakSol hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm f Vprev
      hsol'
    exact ⟨U, fun j ↦ (hU j).trans (hVprev j)⟩

end TauCeti.PDE
