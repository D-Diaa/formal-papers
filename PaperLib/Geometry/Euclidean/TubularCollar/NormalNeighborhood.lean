module

public import PaperLib.Geometry.Euclidean.TubularCollar.CmDomain

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Foote--Krantz--Parks--Henry Normal Neighborhood Theorem ($m \ge 2$)

Proof of the normal neighborhood and signed-distance regularity theorem for bounded $C^m$ domains
$\Omega \subset \mathbb{R}^n$ ($n \ge 1$, $m \ge 2$), establishing the existence of a uniform
collar radius $r > 0$ on $B_r(\partial\Omega) = \{x \in \mathbb{R}^n \mid d(x, \partial\Omega) <
r\}$ with unique nearest boundary projections $\pi = P_{\partial\Omega} \in C^{m-1}$, Foote's
sharp $C^m$ regularity bootstrap for the Hiriart-Urruty oriented distance $t_\Omega$,
normal-coordinate diffeomorphisms $(t_\Omega, \pi) \colon B_r(\partial\Omega) \leftrightarrow
(-r, r) \times \partial\Omega$, eikonal boundary-value uniqueness, and symmetry and normal
annihilation of the shape tensor $\nabla^2 t_\Omega$.

## Main declarations

- `EuclideanGeometry.IsNormalNeighborhoodRadius`: predicate bundling the five structural
  properties of a normal neighborhood radius $r > 0$ on $B_r(\partial\Omega)$.
- `EuclideanGeometry.isNormalNeighborhoodRadius_def`: definitional unfolding lemma.
- `EuclideanGeometry.exists_normalNeighborhood_radius`: existence of $r > 0$ satisfying
  `EuclideanGeometry.IsNormalNeighborhoodRadius Ω m r` for every bounded $C^m$ domain
  ($n \ge 1$, $m \ge 2$).
-/

@[expose] public section

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

namespace EuclideanGeometry

section NormalNeighborhood

variable {n : ℕ} {m : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Predicate bundling the five properties of a normal neighborhood radius $r > 0$ for a
bounded $C^m$ domain $\Omega \subset \mathbb{R}^n$ ($m \ge 2$) on
$B_r(\partial\Omega) = \{x \mid d(x, \partial\Omega) < r\}$. -/
def IsNormalNeighborhoodRadius (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : WithTop ℕ∞)
    (r : ℝ) : Prop :=
  let B := tubularNeighborhood (frontier Ω) r
  let π := Metric.nearestPointProj (frontier Ω)
  let t := Metric.orientedDist Ω
  let N := boundaryOuterNormal Ω
  (B = openTube t r ∧
    ∀ x ∈ B, π x ∈ frontier Ω ∧
      (∀ q ∈ frontier Ω, q ≠ π x → dist x (π x) < dist x q) ∧
      t x ∈ Ioo (-r) r ∧
      (t x < 0 ↔ x ∈ Ω) ∧ (t x = 0 ↔ x ∈ frontier Ω) ∧ (0 < t x ↔ x ∈ (closure Ω)ᶜ)) ∧
  (ContDiffOn ℝ (m - 1) π B ∧ π '' B = frontier Ω ∧ (∀ ξ ∈ frontier Ω, π ξ = ξ) ∧
    ContDiffOn ℝ m t B ∧ ∀ x ∈ B, π x = closestPointMap t x) ∧
  ((∀ x ∈ B, (t x, π x) ∈ Ioo (-r) r ×ˢ frontier Ω) ∧
    (∀ p ∈ Ioo (-r) r ×ˢ frontier Ω, p.2 + p.1 • N p.2 ∈ B) ∧
    (∀ x ∈ B, π x + t x • N (π x) = x) ∧
    (∀ p ∈ Ioo (-r) r ×ˢ frontier Ω, (t (p.2 + p.1 • N p.2), π (p.2 + p.1 • N p.2)) = p) ∧
    ContDiffOn ℝ (m - 1) (fun x ↦ (t x, π x)) B ∧
    ContDiffOn ℝ (m - 1)
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 + p.1 • gradient t p.2)
      (Ioo (-r) r ×ˢ B) ∧
    ∀ p ∈ Ioo (-r) r ×ˢ frontier Ω, p.2 + p.1 • gradient t p.2 = p.2 + p.1 • N p.2) ∧
  (IsEikonalOn t B ∧
    (∀ ξ ∈ frontier Ω, t ξ = 0 ∧ ⟪gradient t ξ, N ξ⟫ = 1) ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u B → IsEikonalOn u B → EqOn u 0 (frontier Ω) →
      (∀ ξ ∈ frontier Ω, 0 < ⟪gradient u ξ, N ξ⟫) → EqOn u t B) ∧
  (∀ x ∈ B, N (π x) = gradient t x ∧
    (euclideanHessian t x).IsSymm ∧
    matVecMul (euclideanHessian t x) (gradient t x) = 0)

lemma isNormalNeighborhoodRadius_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : WithTop ℕ∞)
    (r : ℝ) :
    IsNormalNeighborhoodRadius Ω m r =
      let B := tubularNeighborhood (frontier Ω) r
      let π := Metric.nearestPointProj (frontier Ω)
      let t := Metric.orientedDist Ω
      let N := boundaryOuterNormal Ω
      ((B = openTube t r ∧
        ∀ x ∈ B, π x ∈ frontier Ω ∧
          (∀ q ∈ frontier Ω, q ≠ π x → dist x (π x) < dist x q) ∧
          t x ∈ Ioo (-r) r ∧
          (t x < 0 ↔ x ∈ Ω) ∧ (t x = 0 ↔ x ∈ frontier Ω) ∧ (0 < t x ↔ x ∈ (closure Ω)ᶜ)) ∧
      (ContDiffOn ℝ (m - 1) π B ∧ π '' B = frontier Ω ∧ (∀ ξ ∈ frontier Ω, π ξ = ξ) ∧
        ContDiffOn ℝ m t B ∧ ∀ x ∈ B, π x = closestPointMap t x) ∧
      ((∀ x ∈ B, (t x, π x) ∈ Ioo (-r) r ×ˢ frontier Ω) ∧
        (∀ p ∈ Ioo (-r) r ×ˢ frontier Ω, p.2 + p.1 • N p.2 ∈ B) ∧
        (∀ x ∈ B, π x + t x • N (π x) = x) ∧
        (∀ p ∈ Ioo (-r) r ×ˢ frontier Ω, (t (p.2 + p.1 • N p.2), π (p.2 + p.1 • N p.2)) = p) ∧
        ContDiffOn ℝ (m - 1) (fun x ↦ (t x, π x)) B ∧
        ContDiffOn ℝ (m - 1)
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 + p.1 • gradient t p.2)
          (Ioo (-r) r ×ˢ B) ∧
        ∀ p ∈ Ioo (-r) r ×ˢ frontier Ω, p.2 + p.1 • gradient t p.2 = p.2 + p.1 • N p.2) ∧
      (IsEikonalOn t B ∧
        (∀ ξ ∈ frontier Ω, t ξ = 0 ∧ ⟪gradient t ξ, N ξ⟫ = 1) ∧
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 2 u B → IsEikonalOn u B → EqOn u 0 (frontier Ω) →
          (∀ ξ ∈ frontier Ω, 0 < ⟪gradient u ξ, N ξ⟫) → EqOn u t B) ∧
      (∀ x ∈ B, N (π x) = gradient t x ∧
        (euclideanHessian t x).IsSymm ∧
        matVecMul (euclideanHessian t x) (gradient t x) = 0)) := rfl

private lemma withTopENat_sub_one_props {m : WithTop ℕ∞} (hm : 2 ≤ m) :
    1 ≤ m - 1 ∧ m - 1 ≤ m ∧ (m - 1) + 1 ≤ m ∧ m - 1 ≠ 0 := by
  cases m with
  | top =>
    rw [← WithTop.coe_one, WithTop.top_sub_coe]
    simp
  | coe m' =>
    cases m' with
    | top =>
      have htop1 : ((⊤ : ℕ∞) : WithTop ℕ∞) - 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
      rw [htop1]
      simp
    | coe k =>
      have hk : 2 ≤ k := by
        rw [← Nat.cast_ofNat] at hm
        exact Nat.cast_le.mp hm
      have hsub : (((k : ℕ∞) : WithTop ℕ∞) - 1) = (((k - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
      have hadd : (((k - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 =
          (((k - 1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
      rw [hsub]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← Nat.cast_one]; exact Nat.cast_le.mpr (by omega)
      · exact Nat.cast_le.mpr (by omega)
      · rw [hadd]; exact Nat.cast_le.mpr (by omega)
      · intro h0
        rw [← Nat.cast_zero] at h0
        have hk0 : k - 1 = 0 := Nat.cast_injective h0
        omega

private lemma withTopENat_coe_sub_add {m' : ℕ∞} (hm : 2 ≤ (m' : WithTop ℕ∞)) :
    ((m' : WithTop ℕ∞) - 1) + 1 = (m' : WithTop ℕ∞) := by
  cases m' with
  | top =>
    have htop1 : ((⊤ : ℕ∞) : WithTop ℕ∞) - 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
    rw [htop1]
    simp
  | coe k =>
    have hk : 2 ≤ k := by
      rw [← Nat.cast_ofNat] at hm
      exact Nat.cast_le.mp hm
    have hsub : (((k : ℕ∞) : WithTop ℕ∞) - 1) = (((k - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
    have hadd : (((k - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 =
        (((k - 1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
    rw [hsub, hadd]
    exact congrArg Nat.cast (by omega : (k - 1) + 1 = k)

private lemma grad_ne_zero_of_fderiv_ne_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hd : fderiv ℝ φ ξ ≠ 0) : gradient φ ξ ≠ 0 := by
  intro h0
  apply hd
  ext v
  have hv := DFunLike.congr_fun (congrArg (InnerProductSpace.toDual ℝ _) h0) v
  rwa [toDual_gradient, map_zero] at hv

private lemma fderiv_ne_zero_of_grad_ne_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hg : gradient φ ξ ≠ 0) : fderiv ℝ φ ξ ≠ 0 := by
  intro h0
  apply hg
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, h0, map_zero]

private lemma exists_local_tangent_bound (hm : 2 ≤ m) (hΩ : IsBoundedCmDomain Ω m)
    {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ frontier Ω) :
    ∃ δ > 0, ∃ C > 0, ∀ ξ ∈ frontier Ω ∩ Metric.ball ξ₀ δ, ∀ y ∈ frontier Ω,
      |⟪boundaryOuterNormal Ω ξ, y - ξ⟫| ≤ C * ‖y - ξ‖ ^ 2 := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  obtain ⟨U₀, φ, hU₀, hξ₀U₀, hφ, hgrad₀, hΩU₀, hfrU₀⟩ := hΩ.exists_definingFun_eq_sets hm1 hξ₀
  have hd₀ : fderiv ℝ φ ξ₀ ≠ 0 := (hgrad₀ ξ₀ hξ₀U₀).2
  have hφ2 : ContDiffOn ℝ 2 φ U₀ := hφ.of_le hm
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient φ
  let toVec :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
  have hg1 : ContDiffOn ℝ 1 g U₀ :=
    toVec.contDiff.comp_contDiffOn (hφ2.fderiv_of_isOpen hU₀ (by norm_num))
  have hg_cont : ContinuousOn g U₀ := hg1.continuousOn
  have hdg_cont : ContinuousOn (fderiv ℝ g) U₀ := hg1.continuousOn_fderiv_of_isOpen hU₀ le_rfl
  have hg₀_ne : g ξ₀ ≠ 0 := grad_ne_zero_of_fderiv_ne_zero hd₀
  let c : ℝ := ‖g ξ₀‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hg₀_ne)
  let W₁ : Set (EuclideanSpace ℝ (Fin n)) := U₀ ∩ g ⁻¹' {v | c < ‖v‖}
  have hW₁_open : IsOpen W₁ :=
    hg_cont.isOpen_inter_preimage hU₀ (isOpen_lt continuous_const continuous_norm)
  have hξ₀_W₁ : ξ₀ ∈ W₁ := ⟨hξ₀U₀, by simp [c, half_lt_self (norm_pos_iff.mpr hg₀_ne)]⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hW₁_open ξ₀ hξ₀_W₁
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall ξ₀ (2 * δ)
  have hK_sub : K ⊆ W₁ := fun z hz ↦ hε_sub (by
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    dsimp [δ] at hz
    linarith)
  have hK_U₀ : K ⊆ U₀ := fun z hz ↦ (hK_sub hz).1
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall ξ₀ (2 * δ)).exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn (hdg_cont.mono hK_U₀))
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hdg_bound : ∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ M := fun z hz ↦ by
    have h1 := hM₀ z hz
    simp only [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M₀ 0)
  have hg_lip : ∀ ξ ∈ K, ∀ z ∈ K, ‖g z - g ξ‖ ≤ M * ‖z - ξ‖ := fun ξ hξK z hzK ↦
    (convex_closedBall ξ₀ (2 * δ)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hg1.differentiableOn one_ne_zero).differentiableAt (hU₀.mem_nhds (hK_U₀ hw)))
      hdg_bound hξK hzK
  let C : ℝ := max (M / c) δ⁻¹
  have hC_pos : 0 < C := lt_max_of_lt_right (inv_pos.mpr hδ_pos)
  refine ⟨δ, hδ_pos, C, hC_pos, fun ξ hξ y hy ↦ ?_⟩
  have hξ_ball : dist ξ ξ₀ < δ := Metric.mem_ball.mp hξ.2
  have hξK : ξ ∈ K := by
    rw [Metric.mem_closedBall]; linarith
  have hξW₁ : ξ ∈ W₁ := hK_sub hξK
  have hgξ_ge : c ≤ ‖g ξ‖ := le_of_lt hξW₁.2
  have hgξ_ne : g ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc_pos hgξ_ge)
  have hNξ : boundaryOuterNormal Ω ξ = ‖g ξ‖⁻¹ • g ξ := by
    have hφ1 : ContDiffOn ℝ 1 φ U₀ := hφ.of_le hm1
    have hdξ : fderiv ℝ φ ξ ≠ 0 := fderiv_ne_zero_of_grad_ne_zero hgξ_ne
    exact hΩ.boundaryOuterNormal_eq_of_definingFun hξ.1 hU₀ hξW₁.1 hφ1 hdξ hΩU₀ hfrU₀
  by_cases hy_near : y ∈ Metric.ball ξ₀ (2 * δ)
  · have hyK : y ∈ K := Metric.ball_subset_closedBall hy_near
    have hyW₁ : y ∈ W₁ := hK_sub hyK
    have hφξ : φ ξ = 0 := (hfrU₀ ▸ ⟨hξ.1, hξW₁.1⟩ : ξ ∈ {z ∈ U₀ | φ z = 0}).2
    have hφy : φ y = 0 := (hfrU₀ ▸ ⟨hy, hyW₁.1⟩ : y ∈ {z ∈ U₀ | φ z = 0}).2
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ z - ⟪g ξ, z - ξ⟫
    have hseg_K : segment ℝ ξ y ⊆ K := (convex_closedBall ξ₀ (2 * δ)).segment_subset hξK hyK
    have hψ_diff : ∀ z ∈ segment ℝ ξ y, DifferentiableAt ℝ ψ z := fun z hz ↦
      ((hφ2.differentiableOn (by norm_num)).differentiableAt (hU₀.mem_nhds (hK_U₀ (hseg_K hz)))).sub
        ((innerSL ℝ (g ξ)).differentiableAt.comp z ((differentiableAt_id).sub_const ξ))
    have hψ_bound : ∀ z ∈ segment ℝ ξ y, ‖fderiv ℝ ψ z‖ ≤ M * ‖y - ξ‖ := by
      intro z hz
      have hzK : z ∈ K := hseg_K hz
      have hfdφ : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (g z)) z :=
        ((hφ2.differentiableOn (by norm_num)).hasGradientAt (hU₀.mem_nhds (hK_U₀ hzK))).hasFDerivAt
      have hfd_lin : HasFDerivAt (fun w ↦ ⟪g ξ, w - ξ⟫) (innerSL ℝ (g ξ)) z := by
        convert (innerSL ℝ (g ξ)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const ξ) using 1
        · rfl
        · exact (ContinuousLinearMap.comp_id (innerSL ℝ (g ξ))).symm
      have hfdψ : fderiv ℝ ψ z = innerSL ℝ (g z - g ξ) := by
        ext v
        have h := DFunLike.congr_fun (hfdφ.fun_sub hfd_lin).fderiv v
        simpa [InnerProductSpace.toDual_apply_apply, inner_sub_left] using h
      rw [hfdψ, innerSL_apply_norm]
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hsub_seg : (a • ξ + b • y) - ξ = b • (y - ξ) := by
        have h1 : a = 1 - b := by linarith
        rw [h1, sub_smul, one_smul, smul_sub]; abel
      have hnorm_seg : ‖(a • ξ + b • y) - ξ‖ ≤ ‖y - ξ‖ := by
        rw [hsub_seg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      exact (hg_lip ξ hξK _ hzK).trans (mul_le_mul_of_nonneg_left hnorm_seg hM_nonneg)
    have hψ_mvt := (convex_segment ξ y).norm_image_sub_le_of_norm_fderiv_le
      hψ_diff hψ_bound (left_mem_segment ℝ ξ y) (right_mem_segment ℝ ξ y)
    have hψ_diff_val : ψ y - ψ ξ = -⟪g ξ, y - ξ⟫ := by simp [ψ, hφξ, hφy]
    rw [hψ_diff_val, Real.norm_eq_abs, abs_neg] at hψ_mvt
    have hinner_N : |⟪boundaryOuterNormal Ω ξ, y - ξ⟫| = ‖g ξ‖⁻¹ * |⟪g ξ, y - ξ⟫| := by
      rw [hNξ, real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    rw [hinner_N]
    calc ‖g ξ‖⁻¹ * |⟪g ξ, y - ξ⟫|
        ≤ c⁻¹ * (M * ‖y - ξ‖ ^ 2) := by
          refine mul_le_mul (inv_anti₀ hc_pos hgξ_ge) ?_ (abs_nonneg _) (inv_nonneg.mpr hc_pos.le)
          linarith [sq_nonneg ‖y - ξ‖,
            show (M * ‖y - ξ‖) * ‖y - ξ‖ = M * ‖y - ξ‖ ^ 2 by ring]
      _ = (M / c) * ‖y - ξ‖ ^ 2 := by ring
      _ ≤ C * ‖y - ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [Metric.mem_ball, not_lt] at hy_near
    have hdist_ge : δ ≤ ‖y - ξ‖ := by
      have htri : dist y ξ₀ ≤ dist y ξ + dist ξ ξ₀ := dist_triangle y ξ ξ₀
      rw [← dist_eq_norm]
      linarith
    have hN_norm : ‖boundaryOuterNormal Ω ξ‖ = 1 := hΩ.norm_boundaryOuterNormal_eq_one hm1 hξ.1
    calc |⟪boundaryOuterNormal Ω ξ, y - ξ⟫|
        ≤ ‖boundaryOuterNormal Ω ξ‖ * ‖y - ξ‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖y - ξ‖ := by rw [hN_norm]
      _ ≤ (δ⁻¹ * ‖y - ξ‖) * ‖y - ξ‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ_pos.ne').symm
            _ ≤ δ⁻¹ * ‖y - ξ‖ := mul_le_mul_of_nonneg_left hdist_ge (inv_nonneg.mpr hδ_pos.le)
      _ = δ⁻¹ * ‖y - ξ‖ ^ 2 := by ring
      _ ≤ C * ‖y - ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private lemma exists_global_tangent_radius (hm : 2 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) :
    ∃ r₀ > 0, ∀ ξ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |⟪boundaryOuterNormal Ω ξ, y - ξ⟫| ≤ (1 / (2 * r₀)) * ‖y - ξ‖ ^ 2 := by
  choose δ hδ_pos C hC_pos hbound using fun p : frontier Ω ↦
    exists_local_tangent_bound hm hΩ p.2
  obtain ⟨s, hs⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun p : frontier Ω ↦ Metric.ball p.1 (δ p)) (fun _ ↦ Metric.isOpen_ball)
    fun ξ hξ ↦ mem_iUnion.mpr ⟨⟨ξ, hξ⟩, Metric.mem_ball_self (hδ_pos ⟨ξ, hξ⟩)⟩
  let C_tot : ℝ := 1 + ∑ p ∈ s, C p
  have hC_tot_pos : 0 < C_tot := by
    have hsum_nonneg : 0 ≤ ∑ p ∈ s, C p := Finset.sum_nonneg fun p _ ↦ (hC_pos p).le
    dsimp [C_tot]; linarith
  let r₀ : ℝ := (2 * C_tot)⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (by linarith)
  have hr₀_inv : 1 / (2 * r₀) = C_tot := by
    dsimp [r₀]; field_simp [hC_tot_pos.ne']
  refine ⟨r₀, hr₀_pos, fun ξ hξ y hy ↦ ?_⟩
  obtain ⟨p, hps, hξ_ball⟩ := mem_iUnion₂.mp (hs hξ)
  have h1 := hbound p ξ ⟨hξ, hξ_ball⟩ y hy
  have hC_le : C p ≤ C_tot := by
    have hle := Finset.single_le_sum (fun z _ ↦ (hC_pos z).le) hps
    dsimp [C_tot]; linarith
  rw [hr₀_inv]
  exact h1.trans (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))

private lemma normalRay_unique_nearest_of_tangent_bound (hm : 2 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ ξ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |⟪boundaryOuterNormal Ω ξ, y - ξ⟫| ≤ (1 / (2 * r₀)) * ‖y - ξ‖ ^ 2)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ frontier Ω) {s : ℝ} (hs : s ∈ Ioo (-r₀) r₀) :
    (∀ y ∈ frontier Ω, y ≠ ξ →
      dist (ξ + s • boundaryOuterNormal Ω ξ) ξ < dist (ξ + s • boundaryOuterNormal Ω ξ) y) ∧
    Metric.HasUniqueNearestPoint (frontier Ω) (ξ + s • boundaryOuterNormal Ω ξ) ∧
    Metric.nearestPointProj (frontier Ω) (ξ + s • boundaryOuterNormal Ω ξ) = ξ ∧
    Metric.infDist (ξ + s • boundaryOuterNormal Ω ξ) (frontier Ω) = |s| := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  let N := boundaryOuterNormal Ω
  have hN_norm : ‖N ξ‖ = 1 := hΩ.norm_boundaryOuterNormal_eq_one hm1 hξ
  have hs_abs : |s| < r₀ := abs_lt.mpr hs
  have hcoeff_pos : 0 < 1 - |s| / r₀ := sub_pos.mpr ((div_lt_one hr₀).mpr hs_abs)
  have hdist_self : dist (ξ + s • N ξ) ξ = |s| := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hN_norm, mul_one]
  have hsq_lb : ∀ y ∈ frontier Ω,
      s ^ 2 + (1 - |s| / r₀) * ‖y - ξ‖ ^ 2 ≤ ‖(ξ + s • N ξ) - y‖ ^ 2 := by
    intro y hy
    have hdiff : (ξ + s • N ξ) - y = s • N ξ - (y - ξ) := by abel
    have hsq := norm_sub_sq_real (s • N ξ) (y - ξ)
    rw [norm_smul, Real.norm_eq_abs, hN_norm, mul_one, sq_abs, real_inner_smul_left] at hsq
    have hcs_s : s * ⟪N ξ, y - ξ⟫ ≤ |s| * |⟪N ξ, y - ξ⟫| := by
      rw [← abs_mul]; exact le_abs_self _
    have hb := mul_le_mul_of_nonneg_left (hbound ξ hξ y hy) (abs_nonneg s)
    have hident : |s| * ((1 / (2 * r₀)) * ‖y - ξ‖ ^ 2) = (|s| / (2 * r₀)) * ‖y - ξ‖ ^ 2 := by ring
    have hident2 : (1 - |s| / r₀) * ‖y - ξ‖ ^ 2 =
        ‖y - ξ‖ ^ 2 - 2 * ((|s| / (2 * r₀)) * ‖y - ξ‖ ^ 2) := by ring
    rw [hdiff]
    linarith
  have hstrict : ∀ y ∈ frontier Ω, y ≠ ξ → dist (ξ + s • N ξ) ξ < dist (ξ + s • N ξ) y := by
    intro y hy hne
    have hy_pos : 0 < ‖y - ξ‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have h1 := hsq_lb y hy
    have h2 : s ^ 2 < ‖(ξ + s • N ξ) - y‖ ^ 2 := by
      nlinarith [mul_pos hcoeff_pos hy_pos]
    rw [hdist_self, dist_eq_norm]
    have h3 : |s| ^ 2 < ‖(ξ + s • N ξ) - y‖ ^ 2 := by rwa [sq_abs]
    exact (sq_lt_sq₀ (abs_nonneg s) (norm_nonneg _)).mp h3
  have hmem_proj : ξ ∈ Metric.metricProjSet (frontier Ω) (ξ + s • N ξ) := by
    refine Metric.mem_metricProjSet_iff.mpr ⟨hξ, fun y hy ↦ ?_⟩
    by_cases hyξ : y = ξ
    · subst hyξ; exact le_rfl
    · exact (hstrict y hy hyξ).le
  have hunp : Metric.HasUniqueNearestPoint (frontier Ω) (ξ + s • N ξ) := by
    refine Metric.hasUniqueNearestPoint_iff.mpr ⟨ξ, hmem_proj, fun y hy ↦ ?_⟩
    by_contra hne
    have hy_fr : y ∈ frontier Ω := (Metric.mem_metricProjSet_iff.mp hy).1
    have hle := (Metric.mem_metricProjSet_iff.mp hy).2 ξ hξ
    linarith [hstrict y hy_fr hne]
  have hproj_eq : Metric.nearestPointProj (frontier Ω) (ξ + s • N ξ) = ξ :=
    (Metric.eq_nearestPointProj_of_mem_unpSet (Metric.mem_unpSet_iff.mpr hunp) hmem_proj).symm
  have hinf_eq : Metric.infDist (ξ + s • N ξ) (frontier Ω) = |s| := by
    rw [← (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hmem_proj).2, hdist_self]
  exact ⟨hstrict, hunp, hproj_eq, hinf_eq⟩

private lemma exists_local_boundary_chart (hm : 2 ≤ m) (hΩ : IsBoundedCmDomain Ω m)
    {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ frontier Ω) :
    ∃ U₀ : Set (EuclideanSpace ℝ (Fin n)), ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsOpen U₀ ∧ ξ₀ ∈ U₀ ∧ ContDiffOn ℝ m φ U₀ ∧ fderiv ℝ φ ξ₀ ≠ 0 ∧
      Ω ∩ U₀ = {x ∈ U₀ | φ x < 0} ∧ frontier Ω ∩ U₀ = {x ∈ U₀ | φ x = 0} ∧
      ∃ V : Set (fderiv ℝ φ ξ₀).ker, ∃ G : (fderiv ℝ φ ξ₀).ker → EuclideanSpace ℝ (Fin n),
        IsOpen V ∧ (0 : (fderiv ℝ φ ξ₀).ker) ∈ V ∧ ContDiffOn ℝ m G V ∧ G 0 = ξ₀ ∧
        (∀ w ∈ V, G w ∈ frontier Ω ∩ U₀) ∧
        (∀ u : (fderiv ℝ φ ξ₀).ker, fderiv ℝ G 0 u ∈ (fderiv ℝ φ ξ₀).ker) ∧
        Function.Injective (fderiv ℝ G 0) ∧
        (∀ v ∈ (fderiv ℝ φ ξ₀).ker, ∃ u : (fderiv ℝ φ ξ₀).ker, fderiv ℝ G 0 u = v) := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  obtain ⟨U₀, φ, hU₀, hξ₀U₀, hφ, hgrad₀, hΩU₀, hfrU₀⟩ := hΩ.exists_definingFun_eq_sets hm1 hξ₀
  have hd₀ : fderiv ℝ φ ξ₀ ≠ 0 := (hgrad₀ ξ₀ hξ₀U₀).2
  have hm_ne0 : m ≠ 0 := by rintro rfl; simp at hm
  have hφAt : ∀ z ∈ U₀, ContDiffAt ℝ m φ z := fun z hz ↦ hφ.contDiffAt (hU₀.mem_nhds hz)
  have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ ξ₀) ξ₀ :=
    (hφAt ξ₀ hξ₀U₀).hasStrictFDerivAt_fderiv hm_ne0
  obtain ⟨v₀, hv₀⟩ := ContinuousLinearMap.exists_ne_zero hd₀
  have hrange : (fderiv ℝ φ ξ₀).range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨(y / fderiv ℝ φ ξ₀ v₀) • v₀, ?_⟩
    simp [div_mul_cancel₀ _ hv₀]
  have hker : (fderiv ℝ φ ξ₀).ker.ClosedComplemented :=
    (fderiv ℝ φ ξ₀).ker_closedComplemented_of_finiteDimensional_range
  obtain ⟨e, hξ₀_src, he_src_sub, he_C, he_symm_C, hslice⟩ :=
    hstrict.exists_isSliceChart_preimage_zero hrange hker hU₀ hξ₀U₀ hφAt
  let T := (fderiv ℝ φ ξ₀).ker
  let emb : T → EuclideanSpace ℝ (Fin n) := fun w ↦ e ξ₀ + (w : EuclideanSpace ℝ (Fin n))
  have hemb_cont : Continuous emb := continuous_const.add continuous_subtype_val
  have hemb_C : ContDiff ℝ m emb := contDiff_const.add T.subtypeL.contDiff
  let V : Set T := emb ⁻¹' e.target
  have hV_open : IsOpen V := e.open_target.preimage hemb_cont
  have h0V : (0 : T) ∈ V := by
    change e ξ₀ + ((0 : T) : EuclideanSpace ℝ (Fin n)) ∈ e.target
    simpa using e.map_source hξ₀_src
  let G : T → EuclideanSpace ℝ (Fin n) := fun w ↦ e.symm (emb w)
  have hG_C : ContDiffOn ℝ m G V := fun w hw ↦
    ((he_symm_C (emb w) hw).comp w (hemb_C.contDiffAt)).contDiffWithinAt
  have hG0 : G 0 = ξ₀ := by
    dsimp [G, emb]
    simpa using e.left_inv hξ₀_src
  have hφξ₀ : φ ξ₀ = 0 := (hfrU₀ ▸ ⟨hξ₀, hξ₀U₀⟩ : ξ₀ ∈ {x ∈ U₀ | φ x = 0}).2
  have heξ₀_ker : e ξ₀ ∈ T := (hslice.mem_iff hξ₀_src).mp hφξ₀
  have hGV_mem : ∀ w ∈ V, G w ∈ frontier Ω ∩ U₀ := by
    intro w hw
    have hsrc : G w ∈ e.source := e.map_target hw
    have hemb_ker : emb w ∈ T := Submodule.add_mem T heξ₀_ker w.2
    have hφGw : φ (G w) = 0 := by
      change G w ∈ φ ⁻¹' {0}
      rw [hslice.mem_iff hsrc]
      have hrt : e (G w) = emb w := e.right_inv hw
      rwa [hrt]
    have hGwU₀ : G w ∈ U₀ := he_src_sub hsrc
    exact ⟨(hfrU₀.symm ▸ ⟨hGwU₀, hφGw⟩ : G w ∈ frontier Ω ∩ U₀).1, hGwU₀⟩
  have hG_diff0 : DifferentiableAt ℝ G 0 :=
    (hG_C.differentiableOn hm_ne0).differentiableAt (hV_open.mem_nhds h0V)
  have hφ_diff0 : DifferentiableAt ℝ φ ξ₀ :=
    ((hφ.of_le hm1).differentiableOn one_ne_zero).differentiableAt (hU₀.mem_nhds hξ₀U₀)
  have he_diff0 : DifferentiableAt ℝ e ξ₀ := (he_C ξ₀ hξ₀_src).differentiableAt hm_ne0
  have hG_ker : ∀ u : T, fderiv ℝ G 0 u ∈ T := by
    intro u
    have hev0 : (φ ∘ G) =ᶠ[𝓝 (0 : T)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hV_open.mem_nhds h0V] with w hw
      have hGw := hGV_mem w hw
      exact (hfrU₀ ▸ hGw : G w ∈ {x ∈ U₀ | φ x = 0}).2
    have hcomp := (hG0 ▸ hφ_diff0).hasFDerivAt.comp (0 : T) hG_diff0.hasFDerivAt
    have h0 := DFunLike.congr_fun
      ((hcomp.congr_of_eventuallyEq hev0.symm).unique (hasFDerivAt_const (0 : ℝ) (0 : T))) u
    rw [hG0] at h0
    simpa [T, LinearMap.mem_ker] using h0
  have hG_inj : Function.Injective (fderiv ℝ G 0) := by
    have hev_id : (e ∘ G) =ᶠ[𝓝 (0 : T)] emb := by
      filter_upwards [hV_open.mem_nhds h0V] with w hw
      exact e.right_inv hw
    have hcomp := (hG0 ▸ he_diff0).hasFDerivAt.comp (0 : T) hG_diff0.hasFDerivAt
    have hemb_fd : HasFDerivAt emb T.subtypeL (0 : T) := by
      simpa [emb] using (hasFDerivAt_const (e ξ₀) (0 : T)).fun_add T.subtypeL.hasFDerivAt
    have heq := (hcomp.congr_of_eventuallyEq hev_id.symm).unique hemb_fd
    intro u₁ u₂ hu
    have h1 := DFunLike.congr_fun heq u₁
    have h2 := DFunLike.congr_fun heq u₂
    simp only [ContinuousLinearMap.comp_apply, hu] at h1
    apply Subtype.ext
    change T.subtypeL u₁ = T.subtypeL u₂
    rw [← h1, ← h2]
    exact (ContinuousLinearMap.comp_apply _ _ u₂).symm
  let L_sub : T →ₗ[ℝ] T :=
    { toFun := fun u ↦ ⟨fderiv ℝ G 0 u, hG_ker u⟩
      map_add' := fun u v ↦ Subtype.ext (map_add _ u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul _ c u) }
  have hL_inj : Function.Injective L_sub := fun u₁ u₂ h ↦
    hG_inj (congrArg Subtype.val h)
  have hL_surj : Function.Surjective L_sub := LinearMap.injective_iff_surjective.mp hL_inj
  refine ⟨U₀, φ, hU₀, hξ₀U₀, hφ, hd₀, hΩU₀, hfrU₀, V, G, hV_open, h0V, hG_C, hG0, hGV_mem,
    hG_ker, hG_inj, fun v hv ↦ ?_⟩
  obtain ⟨u, hu⟩ := hL_surj ⟨v, hv⟩
  exact ⟨u, congrArg Subtype.val hu⟩

private lemma normalRay_surj_and_orientedDist (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ ξ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |⟪boundaryOuterNormal Ω ξ, y - ξ⟫| ≤ (1 / (2 * r₀)) * ‖y - ξ‖ ^ 2) :
    (∀ x ∈ tubularNeighborhood (frontier Ω) r₀,
      let π := Metric.nearestPointProj (frontier Ω)
      let N := boundaryOuterNormal Ω
      π x ∈ frontier Ω ∧
      (∀ q ∈ frontier Ω, q ≠ π x → dist x (π x) < dist x q) ∧
      π x + Metric.orientedDist Ω x • N (π x) = x) ∧
    (∀ ξ ∈ frontier Ω, ∀ s ∈ Ioo (-r₀) r₀,
      Metric.orientedDist Ω (ξ + s • boundaryOuterNormal Ω ξ) = s) := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  let N := boundaryOuterNormal Ω
  let π := Metric.nearestPointProj (frontier Ω)
  have hnormal_rep : ∀ x ∈ tubularNeighborhood (frontier Ω) r₀,
      ∃ ξ ∈ frontier Ω, ∃ s ∈ Ioo (-r₀) r₀, x = ξ + s • N ξ := by
    intro x hx
    obtain ⟨ξ, hξ_fr, hξ_min⟩ := hΩ.isCompact_frontier.exists_isMinOn
      (hΩ.frontier_nonempty hn) (continuous_const.dist continuous_id).continuousOn
    have hξ_proj : ξ ∈ Metric.metricProjSet (frontier Ω) x :=
      Metric.mem_metricProjSet_iff.mpr ⟨hξ_fr, fun q hq ↦ by have hle := hξ_min hq; exact hle⟩
    have hdist_lt : ‖x - ξ‖ < r₀ := by
      rw [← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hξ_proj).2]
      exact hx
    obtain ⟨U₀, φ, hU₀, hξU₀, hφ, hd₀, hΩU₀, hfrU₀, V, G, hV_open, h0V, hG_C, hG0, hGV_mem,
      _, _, hG_surj⟩ := exists_local_boundary_chart hm hΩ hξ_fr
    have hG_diff0 : DifferentiableAt ℝ G 0 :=
      (hG_C.differentiableOn (by rintro rfl; simp at hm)).differentiableAt (hV_open.mem_nhds h0V)
    have hloc_min : IsLocalMin (fun w : (fderiv ℝ φ ξ).ker ↦ (1 / 2 : ℝ) * ‖G w - x‖ ^ 2) 0 := by
      refine Eventually.filter_mono (le_refl _) ?_
      filter_upwards [hV_open.mem_nhds h0V] with w hw
      have hGw_fr : G w ∈ frontier Ω := (hGV_mem w hw).1
      have hle_dist : dist x ξ ≤ dist x (G w) := hξ_min hGw_fr
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x ξ, norm_sub_rev x (G w)] at hle_dist
      rw [hG0]
      have hsq : ‖ξ - x‖ ^ 2 ≤ ‖G w - x‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle_dist
      linarith
    have horth_ker : ∀ v ∈ (fderiv ℝ φ ξ).ker, ⟪ξ - x, v⟫ = 0 := by
      intro v hv
      obtain ⟨u, rfl⟩ := hG_surj v hv
      simpa [hG0] using inner_fderiv_eq_zero_of_isLocalMin_half_norm_sq hloc_min hG_diff0 u
    have hNξ : N ξ = ‖gradient φ ξ‖⁻¹ • gradient φ ξ :=
      hΩ.boundaryOuterNormal_eq_of_definingFun hξ_fr hU₀ hξU₀ (hφ.of_le hm1) hd₀ hΩU₀ hfrU₀
    have hN_norm : ‖N ξ‖ = 1 := hΩ.norm_boundaryOuterNormal_eq_one hm1 hξ_fr
    let s : ℝ := ⟪x - ξ, N ξ⟫
    let w_perp : EuclideanSpace ℝ (Fin n) := (x - ξ) - s • N ξ
    have hw_ker : w_perp ∈ (fderiv ℝ φ ξ).ker := by
      rw [LinearMap.mem_ker]
      have hdual := DFunLike.congr_fun (toDual_gradient (f := φ) (x := ξ)) w_perp
      rw [InnerProductSpace.toDual_apply_apply] at hdual
      refine hdual.symm.trans ?_
      have hg_eq : gradient φ ξ = ‖gradient φ ξ‖ • N ξ := by
        have hg_ne : gradient φ ξ ≠ 0 := grad_ne_zero_of_fderiv_ne_zero hd₀
        rw [hNξ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg_ne), one_smul]
      rw [hg_eq, real_inner_smul_left]
      have hinner_w : ⟪N ξ, w_perp⟫ = 0 := by
        dsimp [w_perp, s]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN_norm, one_pow,
          mul_one, real_inner_comm]
        ring
      rw [hinner_w, mul_zero]
    have hw_zero : w_perp = 0 := by
      have h1 : ⟪ξ - x, w_perp⟫ = 0 := horth_ker w_perp hw_ker
      have h2 : ⟪N ξ, w_perp⟫ = 0 := by
        dsimp [w_perp, s]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN_norm, one_pow,
          mul_one, real_inner_comm]
        ring
      have hsq0 : ‖w_perp‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have heq : ⟪w_perp, w_perp⟫ = -⟪ξ - x, w_perp⟫ - s * ⟪N ξ, w_perp⟫ := by
          dsimp [w_perp]
          rw [inner_sub_left, real_inner_smul_left,
            show x - ξ = -(ξ - x) by abel, inner_neg_left]
        rw [heq, h1, h2]
        ring
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hx_eq : x = ξ + s • N ξ := by
      have hsub0 : (x - ξ) - s • N ξ = 0 := hw_zero
      calc x = ξ + (x - ξ) := by abel
        _ = ξ + s • N ξ := by rw [sub_eq_zero.mp hsub0]
    have hs_abs : |s| < r₀ := by
      have hnorm_eq : ‖x - ξ‖ = |s| := by
        rw [hx_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hN_norm, mul_one]
      rwa [← hnorm_eq]
    exact ⟨ξ, hξ_fr, s, abs_lt.mp hs_abs, hx_eq⟩
  have horient : ∀ ξ ∈ frontier Ω, ∀ s ∈ Ioo (-r₀) r₀, Metric.orientedDist Ω (ξ + s • N ξ) = s := by
    intro ξ hξ s hs
    obtain ⟨_, _, _, hinf_eq⟩ := normalRay_unique_nearest_of_tangent_bound hm hΩ hr₀ hbound hξ hs
    obtain ⟨U₀, φ, hU₀, hξU₀, hφ, hgrad₀, hΩU₀, hfrU₀⟩ := hΩ.exists_definingFun_eq_sets hm1 hξ
    have hd₀ : fderiv ℝ φ ξ ≠ 0 := (hgrad₀ ξ hξU₀).2
    have hNξ : N ξ = ‖gradient φ ξ‖⁻¹ • gradient φ ξ :=
      hΩ.boundaryOuterNormal_eq_of_definingFun hξ hU₀ hξU₀ (hφ.of_le hm1) hd₀ hΩU₀ hfrU₀
    have hg_ne : gradient φ ξ ≠ 0 := grad_ne_zero_of_fderiv_ne_zero hd₀
    have hφξ : φ ξ = 0 := (hfrU₀ ▸ ⟨hξ, hξU₀⟩ : ξ ∈ {x ∈ U₀ | φ x = 0}).2
    have hgrad : HasGradientAt φ (gradient φ ξ) ξ :=
      ((hφ.of_le hm1).differentiableOn one_ne_zero).hasGradientAt (hU₀.mem_nhds hξU₀)
    have hfd₀ : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ ξ))
        (ξ + (0 : ℝ) • N ξ) := by simpa only [zero_smul, add_zero] using hgrad.hasFDerivAt
    have hd_ray : HasDerivAt (fun τ : ℝ ↦ φ (ξ + τ • N ξ)) ‖gradient φ ξ‖ 0 := by
      have hcomp := hfd₀.comp_hasDerivAt 0 (((hasDerivAt_id' (0 : ℝ)).smul_const (N ξ)).const_add ξ)
      have hinner_N : ⟪gradient φ ξ, N ξ⟫ = ‖gradient φ ξ‖ := by
        rw [hNξ, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne), one_mul]
      simpa only [Function.comp_def, one_smul, InnerProductSpace.toDual_apply_apply, hinner_N]
        using hcomp
    have hslope : Tendsto (fun τ : ℝ ↦ τ⁻¹ * φ (ξ + τ • N ξ)) (𝓝[≠] 0) (𝓝 ‖gradient φ ξ‖) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hd_ray).congr fun τ ↦ ?_
      simp [slope_def_field, hφξ, div_eq_inv_mul]
    have hray_cont : Continuous (fun τ : ℝ ↦ ξ + τ • N ξ) := by fun_prop
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · have hconn : IsConnected ((fun τ : ℝ ↦ ξ + τ • N ξ) '' Ioo (-r₀) 0) :=
        (isConnected_Ioo (by linarith : -r₀ < 0)).image _ hray_cont.continuousOn
      have hdisj : Disjoint ((fun τ : ℝ ↦ ξ + τ • N ξ) '' Ioo (-r₀) 0) (frontier Ω) := by
        rw [Set.disjoint_left]
        rintro _ ⟨τ, hτ, rfl⟩ hmem_fr
        obtain ⟨_, _, _, hinf_τ⟩ := normalRay_unique_nearest_of_tangent_bound hm hΩ hr₀ hbound hξ
          ⟨hτ.1, hτ.2.trans hr₀⟩
        have h0 : Metric.infDist (ξ + τ • N ξ) (frontier Ω) = 0 :=
          Metric.infDist_zero_of_mem hmem_fr
        rw [hinf_τ, abs_of_neg hτ.2] at h0
        linarith [hτ.2]
      have hsub_union : (fun τ : ℝ ↦ ξ + τ • N ξ) '' Ioo (-r₀) 0 ⊆ Ω ∪ (closure Ω)ᶜ := by
        rintro y hy
        by_cases hycl : y ∈ closure Ω
        · left
          by_contra hyΩ
          exact Set.disjoint_left.mp hdisj hy (hΩ.isOpen.frontier_eq.symm ▸ ⟨hycl, hyΩ⟩)
        · exact Or.inr hycl
      have hev_neg : ∀ᶠ τ : ℝ in 𝓝[<] 0, τ⁻¹ * φ (ξ + τ • N ξ) > 0 :=
        (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx))
          (Ioi_mem_nhds (norm_pos_iff.mpr hg_ne))
      have hev_U₀ : ∀ᶠ τ : ℝ in 𝓝[<] 0, ξ + τ • N ξ ∈ U₀ :=
        nhdsWithin_le_nhds
          (hray_cont.continuousAt.preimage_mem_nhds (by simpa using hU₀.mem_nhds hξU₀))
      have hIoo_lt : ∀ᶠ τ : ℝ in 𝓝[<] 0, τ ∈ Ioo (-r₀) 0 := Ioo_mem_nhdsLT (by linarith : -r₀ < 0)
      have hall : ∀ᶠ τ : ℝ in 𝓝[<] 0,
          τ ∈ Ioo (-r₀) 0 ∧ 0 < τ⁻¹ * φ (ξ + τ • N ξ) ∧ ξ + τ • N ξ ∈ U₀ :=
        hIoo_lt.and (hev_neg.and hev_U₀)
      obtain ⟨τ₀, hτ₀_Ioo, hτ₀_slope, hτ₀_U₀⟩ := hall.exists
      have hφτ₀_neg : φ (ξ + τ₀ • N ξ) < 0 := by
        have hmul := mul_neg_of_neg_of_pos hτ₀_Ioo.2 hτ₀_slope
        rwa [← mul_assoc, mul_inv_cancel₀ hτ₀_Ioo.2.ne, one_mul] at hmul
      have hτ₀_Ω : ξ + τ₀ • N ξ ∈ Ω :=
        (hΩU₀.symm ▸ ⟨hτ₀_U₀, hφτ₀_neg⟩ : ξ + τ₀ • N ξ ∈ Ω ∩ U₀).1
      have hsub_Ω : (fun τ : ℝ ↦ ξ + τ • N ξ) '' Ioo (-r₀) 0 ⊆ Ω := by
        rcases hconn.isPreconnected.subset_or_subset hΩ.isOpen isClosed_closure.isOpen_compl
          (Set.disjoint_left.mpr fun z hzΩ hzcl ↦ hzcl (subset_closure hzΩ)) hsub_union
          with hleft | hright
        · exact hleft
        · exfalso
          exact (hright ⟨τ₀, hτ₀_Ioo, rfl⟩) (subset_closure hτ₀_Ω)
      have hs_Ω : ξ + s • N ξ ∈ Ω := hsub_Ω ⟨s, ⟨hs.1, hs_neg⟩, rfl⟩
      rw [hΩ.orientedDist_of_mem_closure hn (subset_closure hs_Ω), hinf_eq, abs_of_neg hs_neg,
        neg_neg]
    · rw [zero_smul, add_zero, hΩ.orientedDist_of_mem_closure hn (frontier_subset_closure hξ),
        Metric.infDist_zero_of_mem hξ, neg_zero]
    · have hconn : IsConnected ((fun τ : ℝ ↦ ξ + τ • N ξ) '' Ioo 0 r₀) :=
        (isConnected_Ioo hr₀).image _ hray_cont.continuousOn
      have hdisj : Disjoint ((fun τ : ℝ ↦ ξ + τ • N ξ) '' Ioo 0 r₀) (frontier Ω) := by
        rw [Set.disjoint_left]
        rintro _ ⟨τ, hτ, rfl⟩ hmem_fr
        obtain ⟨_, _, _, hinf_τ⟩ := normalRay_unique_nearest_of_tangent_bound hm hΩ hr₀ hbound hξ
          ⟨by linarith [hτ.1], hτ.2⟩
        have h0 : Metric.infDist (ξ + τ • N ξ) (frontier Ω) = 0 :=
          Metric.infDist_zero_of_mem hmem_fr
        rw [hinf_τ, abs_of_pos hτ.1] at h0
        linarith [hτ.1]
      have hsub_union : (fun τ : ℝ ↦ ξ + τ • N ξ) '' Ioo 0 r₀ ⊆ Ω ∪ (closure Ω)ᶜ := by
        rintro y hy
        by_cases hycl : y ∈ closure Ω
        · left
          by_contra hyΩ
          exact Set.disjoint_left.mp hdisj hy (hΩ.isOpen.frontier_eq.symm ▸ ⟨hycl, hyΩ⟩)
        · exact Or.inr hycl
      have hev_pos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ⁻¹ * φ (ξ + τ • N ξ) :=
        (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))
          (Ioi_mem_nhds (norm_pos_iff.mpr hg_ne))
      have hev_U₀ : ∀ᶠ τ : ℝ in 𝓝[>] 0, ξ + τ • N ξ ∈ U₀ :=
        nhdsWithin_le_nhds
          (hray_cont.continuousAt.preimage_mem_nhds (by simpa using hU₀.mem_nhds hξU₀))
      have hIoo_gt : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ∈ Ioo 0 r₀ := Ioo_mem_nhdsGT hr₀
      have hall : ∀ᶠ τ : ℝ in 𝓝[>] 0,
          τ ∈ Ioo 0 r₀ ∧ 0 < τ⁻¹ * φ (ξ + τ • N ξ) ∧ ξ + τ • N ξ ∈ U₀ :=
        hIoo_gt.and (hev_pos.and hev_U₀)
      obtain ⟨τ₀, hτ₀_Ioo, hτ₀_slope, hτ₀_U₀⟩ := hall.exists
      have hφτ₀_pos : 0 < φ (ξ + τ₀ • N ξ) := by
        have hmul := mul_pos hτ₀_Ioo.1 hτ₀_slope
        rwa [← mul_assoc, mul_inv_cancel₀ hτ₀_Ioo.1.ne', one_mul] at hmul
      have hτ₀_not_cl : ξ + τ₀ • N ξ ∈ (closure Ω)ᶜ := by
        intro hcl
        have hor : ξ + τ₀ • N ξ ∈ (Ω ∩ U₀) ∪ (frontier Ω ∩ U₀) := by
          rw [← Set.union_inter_distrib_right, hΩ.isOpen.frontier_eq,
            Set.union_sdiff_cancel subset_closure]
          exact ⟨hcl, hτ₀_U₀⟩
        rcases hor with h1 | h2
        · have : φ (ξ + τ₀ • N ξ) < 0 := (hΩU₀ ▸ h1 : ξ + τ₀ • N ξ ∈ {x ∈ U₀ | φ x < 0}).2
          linarith
        · have : φ (ξ + τ₀ • N ξ) = 0 := (hfrU₀ ▸ h2 : ξ + τ₀ • N ξ ∈ {x ∈ U₀ | φ x = 0}).2
          linarith
      have hsub_compl : (fun τ : ℝ ↦ ξ + τ • N ξ) '' Ioo 0 r₀ ⊆ (closure Ω)ᶜ := by
        rcases hconn.isPreconnected.subset_or_subset hΩ.isOpen isClosed_closure.isOpen_compl
          (Set.disjoint_left.mpr fun z hzΩ hzcl ↦ hzcl (subset_closure hzΩ)) hsub_union
          with hleft | hright
        · exfalso
          exact hτ₀_not_cl (subset_closure (hleft ⟨τ₀, hτ₀_Ioo, rfl⟩))
        · exact hright
      have hs_not_cl : ξ + s • N ξ ∈ (closure Ω)ᶜ := hsub_compl ⟨s, ⟨hs_pos, hs.2⟩, rfl⟩
      have hs_not_Ω : ξ + s • N ξ ∈ Ωᶜ := fun hmem ↦ hs_not_cl (subset_closure hmem)
      rw [hΩ.orientedDist_of_mem_compl hn hs_not_Ω, hinf_eq, abs_of_pos hs_pos]
  refine ⟨fun x hx ↦ ?_, horient⟩
  obtain ⟨ξ, hξ, s, hs, rfl⟩ := hnormal_rep x hx
  obtain ⟨hstrict, _, hproj_eq, _⟩ :=
    normalRay_unique_nearest_of_tangent_bound hm hΩ hr₀ hbound hξ hs
  dsimp only [π, N]
  rw [hproj_eq, horient ξ hξ s hs]
  exact ⟨hξ, hstrict, rfl⟩

private lemma exists_local_normal_diffeo (hm : 2 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ ξ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |⟪boundaryOuterNormal Ω ξ, y - ξ⟫| ≤ (1 / (2 * r₀)) * ‖y - ξ‖ ^ 2)
    (horient : ∀ ξ ∈ frontier Ω, ∀ s ∈ Ioo (-r₀) r₀,
      Metric.orientedDist Ω (ξ + s • boundaryOuterNormal Ω ξ) = s)
    {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ frontier Ω) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ ξ₀ ∈ W ∧
      ContDiffOn ℝ (m - 1) (Metric.orientedDist Ω) W ∧
      ContDiffOn ℝ (m - 1) (Metric.nearestPointProj (frontier Ω)) W := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  obtain ⟨hm_sub1, hm_sub_le, hm_sub_add, hm_sub_ne0⟩ := withTopENat_sub_one_props hm
  obtain ⟨U₀, φ, hU₀, hξ₀U₀, hφ, hd₀, hΩU₀, hfrU₀, V, G, hV_open, h0V, hG_C, hG0, hGV_mem,
    hG_ker, hG_inj, hG_surj⟩ := exists_local_boundary_chart hm hΩ hξ₀
  let T := (fderiv ℝ φ ξ₀).ker
  let toVec :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_C : ContDiffOn ℝ (m - 1) (gradient φ) U₀ :=
    toVec.contDiff.comp_contDiffOn (hφ.fderiv_of_isOpen hU₀ hm_sub_add)
  let U' : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U₀ | gradient φ x ≠ 0}
  have hU'_open : IsOpen U' := by
    rw [show U' = U₀ ∩ (gradient φ) ⁻¹' ({0}ᶜ) by ext x; simp [U']]
    exact hgrad_C.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton
  have hg₀_ne : gradient φ ξ₀ ≠ 0 := grad_ne_zero_of_fderiv_ne_zero hd₀
  have hξ₀U' : ξ₀ ∈ U' := ⟨hξ₀U₀, hg₀_ne⟩
  have hU'_sub : U' ⊆ U₀ := fun _ hx ↦ hx.1
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ‖gradient φ x‖⁻¹ • gradient φ x
  have hν_C : ContDiffOn ℝ (m - 1) ν U' := by
    have hgs := hgrad_C.mono hU'_sub
    have hn := ContDiffOn.norm ℝ hgs fun _ hx ↦ hx.2
    exact (hn.inv fun _ hx ↦ norm_ne_zero_iff.mpr hx.2).smul hgs
  have hν_eq_N : ∀ ξ ∈ frontier Ω ∩ U', boundaryOuterNormal Ω ξ = ν ξ := by
    intro ξ hξ
    have hφ1 : ContDiffOn ℝ 1 φ U' := (hφ.of_le hm1).mono hU'_sub
    have hdξ : fderiv ℝ φ ξ ≠ 0 := fderiv_ne_zero_of_grad_ne_zero hξ.2.2
    have hΩU' : Ω ∩ U' = {x ∈ U' | φ x < 0} := by
      ext x; constructor
      · rintro ⟨hxΩ, hxU'⟩; exact ⟨hxU', (hΩU₀ ▸ ⟨hxΩ, hxU'.1⟩ : x ∈ {y ∈ U₀ | φ y < 0}).2⟩
      · rintro ⟨hxU', hφx⟩; exact ⟨(hΩU₀.symm ▸ ⟨hxU'.1, hφx⟩ : x ∈ Ω ∩ U₀).1, hxU'⟩
    have hfrU' : frontier Ω ∩ U' = {x ∈ U' | φ x = 0} := by
      ext x; constructor
      · rintro ⟨hxfr, hxU'⟩; exact ⟨hxU', (hfrU₀ ▸ ⟨hxfr, hxU'.1⟩ : x ∈ {y ∈ U₀ | φ y = 0}).2⟩
      · rintro ⟨hxU', hφx⟩; exact ⟨(hfrU₀.symm ▸ ⟨hxU'.1, hφx⟩ : x ∈ frontier Ω ∩ U₀).1, hxU'⟩
    exact hΩ.boundaryOuterNormal_eq_of_definingFun hξ.1 hU'_open hξ.2 hφ1 hdξ hΩU' hfrU'
  let V' : Set T := V ∩ G ⁻¹' U'
  have hV'_open : IsOpen V' :=
    (hG_C.continuousOn).isOpen_inter_preimage hV_open hU'_open
  have h0V' : (0 : T) ∈ V' := ⟨h0V, by change G 0 ∈ U'; rw [hG0]; exact hξ₀U'⟩
  have hGV'_mem : ∀ w ∈ V', G w ∈ frontier Ω ∩ U' := fun w hw ↦ ⟨(hGV_mem w hw.1).1, hw.2⟩
  let S : Set (T × ℝ) := V' ×ˢ Ioo (-r₀) r₀
  have hS_open : IsOpen S := hV'_open.prod isOpen_Ioo
  have h0S : (0, (0 : ℝ)) ∈ S := ⟨h0V', ⟨neg_lt_zero.mpr hr₀, hr₀⟩⟩
  let Ψ : T × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦ G p.1 + p.2 • ν (G p.1)
  have hG_fst_C : ContDiffOn ℝ (m - 1) (fun p : T × ℝ ↦ G p.1) S :=
    (hG_C.of_le hm_sub_le).comp contDiff_fst.contDiffOn fun p hp ↦ hp.1.1
  have hνG_fst_C : ContDiffOn ℝ (m - 1) (fun p : T × ℝ ↦ ν (G p.1)) S :=
    hν_C.comp hG_fst_C fun p hp ↦ hp.1.2
  have hΨ_C : ContDiffOn ℝ (m - 1) Ψ S :=
    hG_fst_C.add (contDiff_snd.contDiffOn.smul hνG_fst_C)
  let N₀ := boundaryOuterNormal Ω ξ₀
  have hN₀_norm : ‖N₀‖ = 1 := hΩ.norm_boundaryOuterNormal_eq_one hm1 hξ₀
  have hν_G0 : ν (G 0) = N₀ := by
    rw [hG0]
    exact (hν_eq_N ξ₀ ⟨hξ₀, hξ₀U'⟩).symm
  let L : T →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ G 0
  let e₀ : (T × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.comp (ContinuousLinearMap.fst ℝ T ℝ) +
      (ContinuousLinearMap.snd ℝ T ℝ).smulRight N₀
  have hΨ_fd0 : fderiv ℝ Ψ (0, (0 : ℝ)) = e₀ := by
    have h1 : HasFDerivAt (fun p : T × ℝ ↦ G p.1)
        (L.comp (ContinuousLinearMap.fst ℝ T ℝ)) (0, (0 : ℝ)) :=
      ((hG_fst_C.differentiableOn hm_sub_ne0).differentiableAt
        (hS_open.mem_nhds h0S)).hasFDerivAt.congr_fderiv
        (by
          have hGd := (hG_C.differentiableOn (by rintro rfl; simp at hm)).differentiableAt
            (hV_open.mem_nhds h0V)
          exact (hGd.hasFDerivAt.comp (0, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ))).fderiv)
    have h2_snd : HasFDerivAt (fun p : T × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ T ℝ) (0, (0 : ℝ)) :=
      hasFDerivAt_snd (𝕜 := ℝ)
    have h2_ν : DifferentiableAt ℝ (fun p : T × ℝ ↦ ν (G p.1)) (0, (0 : ℝ)) :=
      (hνG_fst_C.differentiableOn hm_sub_ne0).differentiableAt (hS_open.mem_nhds h0S)
    have h2 : HasFDerivAt (fun p : T × ℝ ↦ p.2 • ν (G p.1))
        ((ContinuousLinearMap.snd ℝ T ℝ).smulRight N₀) (0, (0 : ℝ)) := by
      have hsm := h2_snd.smul h2_ν.hasFDerivAt
      convert hsm using 1
      simp [zero_smul, hν_G0]
    exact (h1.add h2).fderiv
  have he₀_inj : Function.Injective e₀.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨w, τ⟩ hmem
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
    have happ : L w + τ • N₀ = 0 := by simpa [e₀] using hmem
    have hLw_ker : L w ∈ T := hG_ker w
    have hinner_Lw : ⟪N₀, L w⟫ = 0 := by
      have hN₀_eq : N₀ = ‖gradient φ ξ₀‖⁻¹ • gradient φ ξ₀ :=
        hΩ.boundaryOuterNormal_eq_of_definingFun hξ₀ hU₀ hξ₀U₀ (hφ.of_le hm1) hd₀ hΩU₀ hfrU₀
      have h0 : fderiv ℝ φ ξ₀ (L w) = 0 := hLw_ker
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at h0
      rw [hN₀_eq, real_inner_smul_left, h0, mul_zero]
    have hτ : τ = 0 := by
      have h0 := congrArg (fun v ↦ ⟪N₀, v⟫) happ
      simp only [inner_add_right, real_inner_smul_right, hinner_Lw, zero_add,
        inner_zero_right] at h0
      rw [real_inner_self_eq_norm_sq, hN₀_norm, one_pow, mul_one] at h0
      exact h0
    have hw : w = 0 := by
      rw [hτ, zero_smul, add_zero] at happ
      exact hG_inj (happ.trans (map_zero L).symm)
    exact Prod.ext hw hτ
  have he₀_surj : Function.Surjective e₀.toLinearMap := by
    intro v
    let τ : ℝ := ⟪N₀, v⟫
    let y : EuclideanSpace ℝ (Fin n) := v - τ • N₀
    have hy_ker : y ∈ T := by
      rw [LinearMap.mem_ker]
      have hdual := DFunLike.congr_fun (toDual_gradient (f := φ) (x := ξ₀)) y
      rw [InnerProductSpace.toDual_apply_apply] at hdual
      refine hdual.symm.trans ?_
      have hg_eq : gradient φ ξ₀ = ‖gradient φ ξ₀‖ • N₀ := by
        have hN₀_eq : N₀ = ‖gradient φ ξ₀‖⁻¹ • gradient φ ξ₀ :=
          hΩ.boundaryOuterNormal_eq_of_definingFun hξ₀ hU₀ hξ₀U₀ (hφ.of_le hm1) hd₀ hΩU₀ hfrU₀
        rw [hN₀_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg₀_ne), one_smul]
      rw [hg_eq, real_inner_smul_left]
      have hinner_y : ⟪N₀, y⟫ = 0 := by
        dsimp [y, τ]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN₀_norm, one_pow,
          mul_one]
        ring
      rw [hinner_y, mul_zero]
    obtain ⟨w, hw⟩ := hG_surj y hy_ker
    refine ⟨(w, τ), ?_⟩
    change L w + τ • N₀ = v
    rw [hw]
    dsimp [y]
    abel
  let eqv : (T × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective e₀.toLinearMap ⟨he₀_inj, he₀_surj⟩).toContinuousLinearEquiv
  have heqv_eq : (eqv : (T × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ Ψ (0, (0 : ℝ)) := by
    rw [hΨ_fd0]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  obtain ⟨Θ, hΘ_coe, h0Θ_src, hΘ_src_sub, hΘ_symm_C⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_C hS_open h0S hm_sub1 heqv_eq
  refine ⟨Θ.target, Θ.open_target, ?_, ?_, ?_⟩
  · have hΨ0 : Ψ (0, (0 : ℝ)) = ξ₀ := by simp [Ψ, hG0]
    rw [← hΨ0, ← hΘ_coe]
    exact Θ.map_source h0Θ_src
  · have ht_eq : EqOn (Metric.orientedDist Ω) (fun x ↦ (Θ.symm x).2) Θ.target := by
      intro x hx
      have hmemS : Θ.symm x ∈ S := hΘ_src_sub (Θ.map_target hx)
      have hx_repr :
          x = G (Θ.symm x).1 + (Θ.symm x).2 • boundaryOuterNormal Ω (G (Θ.symm x).1) := by
        have hrt : Θ (Θ.symm x) = x := Θ.right_inv hx
        rw [hΘ_coe] at hrt
        dsimp [Ψ] at hrt
        rw [← hν_eq_N _ (hGV'_mem _ hmemS.1)] at hrt
        exact hrt.symm
      calc Metric.orientedDist Ω x
          = Metric.orientedDist Ω
              (G (Θ.symm x).1 + (Θ.symm x).2 • boundaryOuterNormal Ω (G (Θ.symm x).1)) :=
            congrArg (Metric.orientedDist Ω) hx_repr
        _ = (Θ.symm x).2 := horient _ (hGV_mem _ hmemS.1.1).1 _ hmemS.2
    exact (contDiff_snd.contDiffOn.comp hΘ_symm_C fun _ _ ↦ Set.mem_univ _).congr ht_eq
  · have hπ_eq : EqOn (Metric.nearestPointProj (frontier Ω)) (fun x ↦ G (Θ.symm x).1) Θ.target := by
      intro x hx
      have hmemS : Θ.symm x ∈ S := hΘ_src_sub (Θ.map_target hx)
      have hx_repr :
          x = G (Θ.symm x).1 + (Θ.symm x).2 • boundaryOuterNormal Ω (G (Θ.symm x).1) := by
        have hrt : Θ (Θ.symm x) = x := Θ.right_inv hx
        rw [hΘ_coe] at hrt
        dsimp [Ψ] at hrt
        rw [← hν_eq_N _ (hGV'_mem _ hmemS.1)] at hrt
        exact hrt.symm
      calc Metric.nearestPointProj (frontier Ω) x
          = Metric.nearestPointProj (frontier Ω)
              (G (Θ.symm x).1 + (Θ.symm x).2 • boundaryOuterNormal Ω (G (Θ.symm x).1)) :=
            congrArg (Metric.nearestPointProj (frontier Ω)) hx_repr
        _ = G (Θ.symm x).1 :=
            (normalRay_unique_nearest_of_tangent_bound hm hΩ hr₀ hbound
              (hGV_mem _ hmemS.1.1).1 hmemS.2).2.2.1
    have hG_sub : ContDiffOn ℝ (m - 1) G V := hG_C.of_le hm_sub_le
    exact (hG_sub.comp (contDiff_fst.contDiffOn.comp hΘ_symm_C fun _ _ ↦ Set.mem_univ _)
      fun x hx ↦ (hΘ_src_sub (Θ.map_target hx)).1.1).congr hπ_eq

/-- **Foote--Krantz--Parks--Henry normal neighborhood theorem.** For $n \ge 1$, $m \ge 2$, and
any bounded $C^m$ domain $\Omega \subset \mathbb{R}^n$, there exists a collar radius $r > 0$
satisfying all five properties of `IsNormalNeighborhoodRadius Ω m r`. -/
theorem exists_normalNeighborhood_radius (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) :
    ∃ r > 0, IsNormalNeighborhoodRadius Ω m r := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  obtain ⟨hm_sub1, _, hm_sub_add, hm_sub_ne0⟩ := withTopENat_sub_one_props hm
  obtain ⟨r₀, hr₀, hbound⟩ := exists_global_tangent_radius hm hΩ
  obtain ⟨hsurj, horient⟩ := normalRay_surj_and_orientedDist hn hm hΩ hr₀ hbound
  choose W hW_open hξ_W ht_W hπ_W using fun p : frontier Ω ↦
    exists_local_normal_diffeo hm hΩ hr₀ hbound horient p.2
  obtain ⟨s, hs⟩ := hΩ.isCompact_frontier.elim_finite_subcover W hW_open fun ξ hξ ↦
    mem_iUnion.mpr ⟨⟨ξ, hξ⟩, hξ_W ⟨ξ, hξ⟩⟩
  let W_tot : Set (EuclideanSpace ℝ (Fin n)) := ⋃ p ∈ s, W p
  have hW_tot_open : IsOpen W_tot := isOpen_biUnion fun p _ ↦ hW_open p
  have hfr_sub_W : frontier Ω ⊆ W_tot := hs
  obtain ⟨δ_reg, hδ_reg_pos, htube_sub_W⟩ :
      ∃ δ_reg > 0, tubularNeighborhood (frontier Ω) δ_reg ⊆ W_tot := by
    by_cases hWc : W_totᶜ.Nonempty
    · obtain ⟨ξ_min, hξ_min_fr, hξ_min_le⟩ := hΩ.isCompact_frontier.exists_isMinOn
        (hΩ.frontier_nonempty hn) (Metric.continuous_infDist_pt W_totᶜ).continuousOn
      have hδ_pos : 0 < Metric.infDist ξ_min W_totᶜ := by
        by_contra hle
        push Not at hle
        have h0 : Metric.infDist ξ_min W_totᶜ = 0 :=
          le_antisymm hle Metric.infDist_nonneg
        have hcl : ξ_min ∈ closure W_totᶜ :=
          (Metric.mem_closure_iff_infDist_zero hWc).mpr h0
        rw [hW_tot_open.isClosed_compl.closure_eq] at hcl
        exact hcl (hfr_sub_W hξ_min_fr)
      refine ⟨Metric.infDist ξ_min W_totᶜ, hδ_pos, fun x hx ↦ ?_⟩
      by_contra hxW
      obtain ⟨ξ, hξ_fr, hξ_dist⟩ := hΩ.isCompact_frontier.exists_isMinOn
        (hΩ.frontier_nonempty hn) (continuous_const.dist continuous_id).continuousOn
      have hξ_proj : ξ ∈ Metric.metricProjSet (frontier Ω) x :=
        Metric.mem_metricProjSet_iff.mpr ⟨hξ_fr, fun q hq ↦ by have hle := hξ_dist hq; exact hle⟩
      have hdxξ : dist x ξ = Metric.infDist x (frontier Ω) :=
        (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hξ_proj).2
      have hle1 : Metric.infDist ξ W_totᶜ ≤ dist ξ x := Metric.infDist_le_dist_of_mem hxW
      have hle2 : Metric.infDist ξ_min W_totᶜ ≤ Metric.infDist ξ W_totᶜ := hξ_min_le hξ_fr
      rw [dist_comm] at hle1
      linarith [mem_tubularNeighborhood_iff.mp hx]
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hWc
      exact ⟨1, zero_lt_one, fun x _ ↦ hWc ▸ Set.mem_univ x⟩
  let r : ℝ := min r₀ δ_reg
  have hr_pos : 0 < r := lt_min hr₀ hδ_reg_pos
  let B := tubularNeighborhood (frontier Ω) r
  let π := Metric.nearestPointProj (frontier Ω)
  let t := Metric.orientedDist Ω
  let N := boundaryOuterNormal Ω
  have hB_open : IsOpen B := isOpen_tubularNeighborhood (frontier Ω) r
  have hB_sub_r₀ : B ⊆ tubularNeighborhood (frontier Ω) r₀ := fun x hx ↦
    lt_of_lt_of_le (mem_tubularNeighborhood_iff.mp hx) (min_le_left _ _)
  have hB_sub_W : B ⊆ W_tot := fun x hx ↦
    htube_sub_W (lt_of_lt_of_le (mem_tubularNeighborhood_iff.mp hx) (min_le_right _ _))
  have ht_Cm1 : ContDiffOn ℝ (m - 1) t B := by
    intro x hx
    obtain ⟨p, _, hxWp⟩ := mem_iUnion₂.mp (hB_sub_W hx)
    exact ((ht_W p).contDiffAt ((hW_open p).mem_nhds hxWp)).contDiffWithinAt
  have hπ_Cm1 : ContDiffOn ℝ (m - 1) π B := by
    intro x hx
    obtain ⟨p, _, hxWp⟩ := mem_iUnion₂.mp (hB_sub_W hx)
    exact ((hπ_W p).contDiffAt ((hW_open p).mem_nhds hxWp)).contDiffWithinAt
  have hB_eq_tube : B = openTube t r := by
    ext x
    simp only [B, mem_tubularNeighborhood_iff, mem_openTube_iff, t,
      hΩ.abs_orientedDist_eq_infDist hn]
  have hgrad_eq_N : ∀ x ∈ B, gradient t x = N (π x) := by
    intro x hx
    obtain ⟨hπ_fr, _, hrepr⟩ := hsurj x (hB_sub_r₀ hx)
    have htx_abs : |t x| < r := by
      rw [← mem_openTube_iff, ← hB_eq_tube]; exact hx
    have htx_Ioo : t x ∈ Ioo (-r₀) r₀ := by
      have h1 := abs_lt.mp htx_abs
      exact ⟨by linarith [min_le_left r₀ δ_reg], by linarith [min_le_left r₀ δ_reg]⟩
    have ht_diff : DifferentiableAt ℝ t x :=
      (ht_Cm1.differentiableOn hm_sub_ne0).differentiableAt (hB_open.mem_nhds hx)
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ π x + τ • N (π x)
    have hγ_s : γ (t x) = x := hrepr
    have hd_γ : HasDerivAt γ (N (π x)) (t x) := by
      have h := ((hasDerivAt_id' (t x)).smul_const (N (π x))).const_add (π x)
      simpa only [one_smul] using h
    have hd_comp : HasDerivAt (t ∘ γ) ⟪gradient t x, N (π x)⟫ (t x) := by
      have hfd : HasFDerivAt t (InnerProductSpace.toDual ℝ _ (gradient t (γ (t x)))) (γ (t x)) := by
        rw [hγ_s]; exact ht_diff.hasGradientAt.hasFDerivAt
      have hc := hfd.comp_hasDerivAt (t x) hd_γ
      rw [hγ_s] at hc
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
    have hev_id : (t ∘ γ) =ᶠ[𝓝 (t x)] id := by
      filter_upwards [isOpen_Ioo.mem_nhds htx_Ioo] with τ hτ
      exact horient (π x) hπ_fr τ hτ
    have hinner1 : ⟪gradient t x, N (π x)⟫ = 1 :=
      (hd_comp.congr_of_eventuallyEq hev_id.symm).unique (hasDerivAt_id (t x))
    have hlip1 : ‖gradient t x‖ ≤ 1 := by
      have hfd_norm :=
        norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (Metric.lipschitzWith_one_orientedDist Ω)
      simp only [NNReal.coe_one] at hfd_norm
      have hdual : ‖gradient t x‖ = ‖fderiv ℝ t x‖ := by
        rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
      simpa [hdual] using hfd_norm
    have hN_norm : ‖N (π x)‖ = 1 := hΩ.norm_boundaryOuterNormal_eq_one hm1 hπ_fr
    have hsq0 : ‖gradient t x - N (π x)‖ ^ 2 = 0 := by
      have h := norm_sub_sq_real (gradient t x) (N (π x))
      rw [hinner1, hN_norm] at h
      nlinarith [norm_nonneg (gradient t x), sq_nonneg ‖gradient t x - N (π x)‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have ht_Cm : ContDiffOn ℝ m t B := by
    cases m with
    | top =>
      rw [← WithTop.coe_one, WithTop.top_sub_coe] at ht_Cm1
      exact ht_Cm1
    | coe m' =>
      rw [← withTopENat_coe_sub_add hm, contDiffOn_succ_iff_fderiv_of_isOpen hB_open]
      refine ⟨ht_Cm1.differentiableOn hm_sub_ne0, fun htop ↦ absurd htop WithTop.coe_ne_top, ?_⟩
      let toDualCLM :=
        (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin n))).toLinearIsometry.toContinuousLinearMap
      have hgrad_Cm1 : ContDiffOn ℝ ((m' : ℕ∞) - 1) (gradient t) B := by
        intro x hx
        have hπx_fr : π x ∈ frontier Ω := (hsurj x (hB_sub_r₀ hx)).1
        obtain ⟨U_ν, ν_loc, hU_ν_open, hπx_U, hν_loc_C, hν_loc_eq⟩ :=
          hΩ.exists_contDiffOn_boundaryOuterNormal_extension hm1 hπx_fr
        let W_x : Set (EuclideanSpace ℝ (Fin n)) := B ∩ π ⁻¹' U_ν
        have hWx_open : IsOpen W_x :=
          (hπ_Cm1.continuousOn).isOpen_inter_preimage hB_open hU_ν_open
        have hx_Wx : x ∈ W_x := ⟨hx, hπx_U⟩
        have heq_Wx : EqOn (gradient t) (ν_loc ∘ π) W_x := by
          intro y hy
          rw [hgrad_eq_N y hy.1, Function.comp_apply]
          exact hν_loc_eq ⟨(hsurj y (hB_sub_r₀ hy.1)).1, hy.2⟩
        have hcomp_C : ContDiffOn ℝ ((m' : ℕ∞) - 1) (ν_loc ∘ π) W_x :=
          hν_loc_C.comp (hπ_Cm1.mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2
        exact ((hcomp_C.congr heq_Wx).contDiffAt (hWx_open.mem_nhds hx_Wx)).contDiffWithinAt
      have hfd_eq : EqOn (fderiv ℝ t) (toDualCLM ∘ gradient t) B := fun x _ ↦ by
        ext v
        exact (DFunLike.congr_fun (toDual_gradient (f := t) (x := x)) v).symm
      exact (toDualCLM.contDiff.comp_contDiffOn hgrad_Cm1).congr hfd_eq
  have ht_C2 : ContDiffOn ℝ 2 t B := ht_Cm.of_le hm
  have heik_t : IsEikonalOn t B :=
    ⟨ht_Cm1.differentiableOn hm_sub_ne0, fun x hx ↦ by
      rw [hgrad_eq_N x hx]
      exact hΩ.norm_boundaryOuterNormal_eq_one hm1 (hsurj x (hB_sub_r₀ hx)).1⟩
  have hfr_sub_B : frontier Ω ⊆ B := fun ξ hξ ↦ by
    rw [mem_tubularNeighborhood_iff, Metric.infDist_zero_of_mem hξ]
    exact hr_pos
  have hπ_on_fr : ∀ ξ ∈ frontier Ω, π ξ = ξ := fun ξ hξ ↦ by
    calc π ξ = π (ξ + (0 : ℝ) • N ξ) := by simp
      _ = ξ := (normalRay_unique_nearest_of_tangent_bound hm hΩ hr₀ hbound hξ
          ⟨neg_lt_zero.mpr hr₀, hr₀⟩).2.2.1
  refine ⟨r, hr_pos, ?_⟩
  refine ⟨⟨hB_eq_tube, fun x hx ↦ ?_⟩,
    ⟨hπ_Cm1, ?_, hπ_on_fr, ht_Cm, fun x hx ↦ ?_⟩,
    ⟨fun x hx ↦ ?_, fun p hp ↦ ?_, fun x hx ↦ (hsurj x (hB_sub_r₀ hx)).2.2,
      fun p hp ↦ ?_, ht_Cm1.prodMk hπ_Cm1, ?_, fun p hp ↦ ?_⟩,
    ⟨heik_t, fun ξ hξ ↦ ?_, fun u huC2 huEik hu0 huPos x hx ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · obtain ⟨hπ_fr, hstrict, _⟩ := hsurj x (hB_sub_r₀ hx)
    have htx_Ioo : t x ∈ Ioo (-r) r :=
      abs_lt.mp (by rw [← mem_openTube_iff, ← hB_eq_tube]; exact hx)
    refine ⟨hπ_fr, hstrict, htx_Ioo, ?_, ?_, ?_⟩
    · constructor
      · intro hlt
        by_contra hnotΩ
        have hnonneg : 0 ≤ t x := by
          change 0 ≤ Metric.orientedDist Ω x
          rw [hΩ.orientedDist_of_mem_compl hn hnotΩ]; exact Metric.infDist_nonneg
        linarith
      · intro hxΩ
        rw [hΩ.orientedDist_of_mem_closure hn (subset_closure hxΩ), neg_lt_zero]
        by_contra hle
        push Not at hle
        have h0 : Metric.infDist x (frontier Ω) = 0 := le_antisymm hle Metric.infDist_nonneg
        have hfr : x ∈ frontier Ω := by
          rwa [← isClosed_frontier.closure_eq,
            Metric.mem_closure_iff_infDist_zero (hΩ.frontier_nonempty hn)]
        rw [hΩ.isOpen.frontier_eq] at hfr
        exact hfr.2 hxΩ
    · constructor
      · intro h0
        have habs0 : Metric.infDist x (frontier Ω) = 0 := by
          rw [← hΩ.abs_orientedDist_eq_infDist hn x, h0, abs_zero]
        rwa [← isClosed_frontier.closure_eq,
          Metric.mem_closure_iff_infDist_zero (hΩ.frontier_nonempty hn)]
      · intro hfr
        rw [hΩ.orientedDist_of_mem_closure hn (frontier_subset_closure hfr),
          Metric.infDist_zero_of_mem hfr, neg_zero]
    · constructor
      · intro hgt
        by_contra hnot_compl
        rw [Set.notMem_compl_iff] at hnot_compl
        have hnonpos : t x ≤ 0 := by
          change Metric.orientedDist Ω x ≤ 0
          rw [hΩ.orientedDist_of_mem_closure hn hnot_compl]
          linarith [Metric.infDist_nonneg (x := x) (s := frontier Ω)]
        linarith
      · intro hcompl
        have hnotΩ : x ∈ Ωᶜ := fun hxΩ ↦ hcompl (subset_closure hxΩ)
        change 0 < Metric.orientedDist Ω x
        rw [hΩ.orientedDist_of_mem_compl hn hnotΩ]
        by_contra hle
        push Not at hle
        have h0 : Metric.infDist x (frontier Ω) = 0 := le_antisymm hle Metric.infDist_nonneg
        have hfr : x ∈ frontier Ω := by
          rwa [← isClosed_frontier.closure_eq,
            Metric.mem_closure_iff_infDist_zero (hΩ.frontier_nonempty hn)]
        exact hcompl (frontier_subset_closure hfr)
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact (hsurj x (hB_sub_r₀ hx)).1
    · intro ξ hξ; exact ⟨ξ, hfr_sub_B hξ, hπ_on_fr ξ hξ⟩
  · have hrepr := (hsurj x (hB_sub_r₀ hx)).2.2
    rw [closestPointMap_def, hgrad_eq_N x hx]
    calc π x = (π x + t x • N (π x)) - t x • N (π x) := by abel
      _ = x - t x • N (π x) := by rw [hrepr]
  · exact Set.mk_mem_prod
      (abs_lt.mp (by rw [← mem_openTube_iff, ← hB_eq_tube]; exact hx))
      (hsurj x (hB_sub_r₀ hx)).1
  · have hp1 : p.1 ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith [hp.1.1, min_le_left r₀ δ_reg], by linarith [hp.1.2, min_le_left r₀ δ_reg]⟩
    rw [mem_tubularNeighborhood_iff,
      (normalRay_unique_nearest_of_tangent_bound hm hΩ hr₀ hbound hp.2 hp1).2.2.2]
    exact abs_lt.mpr hp.1
  · have hp1 : p.1 ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith [hp.1.1, min_le_left r₀ δ_reg], by linarith [hp.1.2, min_le_left r₀ δ_reg]⟩
    refine Prod.ext ?_ ?_
    · exact horient p.2 hp.2 p.1 hp1
    · exact (normalRay_unique_nearest_of_tangent_bound hm hΩ hr₀ hbound hp.2 hp1).2.2.1
  · have hgrad_Cm1 : ContDiffOn ℝ (m - 1) (gradient t) B := by
      let toVec :=
        (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
      exact toVec.contDiff.comp_contDiffOn (ht_Cm.fderiv_of_isOpen hB_open hm_sub_add)
    exact contDiff_snd.contDiffOn.add
      (contDiff_fst.contDiffOn.smul (hgrad_Cm1.comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2))
  · rw [hgrad_eq_N p.2 (hfr_sub_B hp.2), hπ_on_fr p.2 hp.2]
  · have htξ : t ξ = 0 := by
      change Metric.orientedDist Ω ξ = 0
      rw [hΩ.orientedDist_of_mem_closure hn (frontier_subset_closure hξ),
        Metric.infDist_zero_of_mem hξ, neg_zero]
    refine ⟨htξ, ?_⟩
    rw [hgrad_eq_N ξ (hfr_sub_B hξ), hπ_on_fr ξ hξ, real_inner_self_eq_norm_sq,
      hΩ.norm_boundaryOuterNormal_eq_one hm1 hξ, one_pow]
  · have hgrad_u_fr : ∀ ξ ∈ frontier Ω, gradient u ξ = N ξ := by
      intro ξ hξ
      obtain ⟨U₀, φ, hU₀, hξU₀, hφ, hd₀, hΩU₀, hfrU₀, V, G, hV_open, h0V, hG_C, hG0, hGV_mem,
        _, _, hG_surj⟩ := exists_local_boundary_chart hm hΩ hξ
      have hG_diff0 : DifferentiableAt ℝ G 0 :=
        (hG_C.differentiableOn (by rintro rfl; simp at hm)).differentiableAt (hV_open.mem_nhds h0V)
      have hu_diff : DifferentiableAt ℝ u ξ :=
        (huC2.differentiableOn (by norm_num)).differentiableAt (hB_open.mem_nhds (hfr_sub_B hξ))
      have hev0 : (u ∘ G) =ᶠ[𝓝 (0 : (fderiv ℝ φ ξ).ker)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hV_open.mem_nhds h0V] with w hw
        exact hu0 (hGV_mem w hw).1
      have hfd_u : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u (G 0))) (G 0) := by
        rw [hG0]; exact hu_diff.hasGradientAt.hasFDerivAt
      have hcomp := hfd_u.comp (0 : (fderiv ℝ φ ξ).ker) hG_diff0.hasFDerivAt
      have horth : ∀ v ∈ (fderiv ℝ φ ξ).ker, ⟪gradient u ξ, v⟫ = 0 := by
        intro v hv
        obtain ⟨w, rfl⟩ := hG_surj v hv
        have h0 := DFunLike.congr_fun
          ((hcomp.congr_of_eventuallyEq hev0.symm).unique
            (hasFDerivAt_const (0 : ℝ) (0 : (fderiv ℝ φ ξ).ker))) w
        rw [hG0] at h0
        simpa [InnerProductSpace.toDual_apply_apply] using h0
      have hNξ : N ξ = ‖gradient φ ξ‖⁻¹ • gradient φ ξ :=
        hΩ.boundaryOuterNormal_eq_of_definingFun hξ hU₀ hξU₀ (hφ.of_le hm1) hd₀ hΩU₀ hfrU₀
      have hN_norm : ‖N ξ‖ = 1 := hΩ.norm_boundaryOuterNormal_eq_one hm1 hξ
      let c : ℝ := ⟪gradient u ξ, N ξ⟫
      have hc_pos : 0 < c := huPos ξ hξ
      let w_perp := gradient u ξ - c • N ξ
      have hw_ker : w_perp ∈ (fderiv ℝ φ ξ).ker := by
        rw [LinearMap.mem_ker]
        have hdual := DFunLike.congr_fun (toDual_gradient (f := φ) (x := ξ)) w_perp
        rw [InnerProductSpace.toDual_apply_apply] at hdual
        refine hdual.symm.trans ?_
        have hg_eq : gradient φ ξ = ‖gradient φ ξ‖ • N ξ := by
          have hg_ne : gradient φ ξ ≠ 0 := grad_ne_zero_of_fderiv_ne_zero hd₀
          rw [hNξ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg_ne), one_smul]
        rw [hg_eq, real_inner_smul_left]
        have hinner_w : ⟪N ξ, w_perp⟫ = 0 := by
          dsimp [w_perp, c]
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN_norm, one_pow,
            mul_one, real_inner_comm]
          ring
        rw [hinner_w, mul_zero]
      have hw_zero : w_perp = 0 := by
        have h1 : ⟪gradient u ξ, w_perp⟫ = 0 := horth w_perp hw_ker
        have h2 : ⟪N ξ, w_perp⟫ = 0 := by
          dsimp [w_perp, c]
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN_norm, one_pow,
            mul_one, real_inner_comm]
          ring
        have hsq0 : ‖w_perp‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          have heq : ⟪w_perp, w_perp⟫ = ⟪gradient u ξ, w_perp⟫ - c * ⟪N ξ, w_perp⟫ := by
            dsimp [w_perp]
            rw [inner_sub_left, real_inner_smul_left]
          rw [heq, h1, h2]; ring
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hu_eq_cN : gradient u ξ = c • N ξ := sub_eq_zero.mp hw_zero
      have hc1 : c = 1 := by
        have h1 : ‖gradient u ξ‖ = 1 := huEik.2 ξ (hfr_sub_B hξ)
        rw [hu_eq_cN, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hN_norm, mul_one] at h1
        exact h1
      rw [hu_eq_cN, hc1, one_smul]
    obtain ⟨hπ_fr, _, hrepr⟩ := hsurj x (hB_sub_r₀ hx)
    have htx_abs : |t x| < r := by rw [← mem_openTube_iff, ← hB_eq_tube]; exact hx
    have hseg : ∀ τ ∈ uIcc 0 (t x), normalRay u (π x) τ ∈ B := by
      intro τ hτ
      have hτ_abs : |τ| ≤ |t x| := by
        rcases le_total 0 (t x) with h0 | h0
        · rw [uIcc_of_le h0] at hτ
          rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]
          exact hτ.2
        · rw [uIcc_of_ge h0] at hτ
          rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]
          linarith [hτ.1]
      have hτ_Ioo : τ ∈ Ioo (-r₀) r₀ := by
        have h1 := abs_lt.mp (lt_of_le_of_lt hτ_abs htx_abs)
        exact ⟨by linarith [min_le_left r₀ δ_reg], by linarith [min_le_left r₀ δ_reg]⟩
      have hinf_ray :=
        (normalRay_unique_nearest_of_tangent_bound hm hΩ hr₀ hbound (ξ := π x) hπ_fr hτ_Ioo).2.2.2
      rw [normalRay_def, hgrad_u_fr (π x) hπ_fr, mem_tubularNeighborhood_iff, hinf_ray]
      exact lt_of_le_of_lt hτ_abs htx_abs
    have hx_ray : x = normalRay u (π x) (t x) := by
      rw [normalRay_def, hgrad_u_fr (π x) hπ_fr, hrepr]
    calc u x = u (normalRay u (π x) (t x)) := congrArg u hx_ray
      _ = u (π x) + t x := signedDist_normalRay_eq hB_open huC2 huEik hseg
      _ = t x := by rw [hu0 hπ_fr, Pi.zero_apply, zero_add]
  · refine ⟨(hgrad_eq_N x hx).symm, ?_, ?_⟩
    · exact euclideanHessian_isSymm ((ht_C2 x hx).contDiffAt (hB_open.mem_nhds hx))
    · exact matVecMul_euclideanHessian_gradient_eq_zero hB_open ht_C2 heik_t hx

end NormalNeighborhood

end EuclideanGeometry
