module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpProfile
public import PaperLib.Probability.JumpDirichletHeatKernel.SpectralEigenvalue
public import PaperLib.Probability.JumpDirichletHeatKernel.SubMarkovKernel
import PaperLib.Probability.JumpDirichletHeatKernel.QuasiconvexLower
import PaperLib.Probability.JumpDirichletHeatKernel.LargeTimeSpectral

/-! # Kim–Kim Boundary Dirichlet Heat-Kernel Estimates on $C^{1,\eta}$ Open Sets
Canonical `PaperLib` megatheorem leaf module formalizing the four-regime Kim–Kim
boundary-decay Dirichlet heat-kernel estimates on $C^{1,\eta}$ open sets $D \subset \mathbb{R}^d$
($d \ge 2$, $\eta \in (\alpha / 2, 1]$) for symmetric pure-jump Hunt processes, together with
(under standard Lean axioms) structural corollaries, explicit super-exponential ($\beta = 2$)
positive model
realizations, sharpness counterexamples, and `@[megatheorem_corollary]` direct consequences for
`ProbabilityTheory.IsJumpHuntHeatKernel`.

## Main declarations
* `SatisfiesKimKimBoundaryBounds`, `satisfiesKimKimBoundaryBounds_iff`,
  `not_satisfiesKimKimBoundaryBounds_rate_zero`, `SatisfiesKimKimBoundaryBounds.mono_rate`:
  four-regime Kim–Kim boundary heat-kernel predicate and comparison-rate monotonicity.
* `SatisfiesKimKimBoundaryBounds.{principalDirichletEigenvalue_pos, exists_largeTimeSpectralBounds,
  exists_untruncated_spectral_bounds, exists_smallTime_lower_of_le_one,
  exists_singleComponent_smallTime_lower_of_gt_one, exists_singleComponent_smallTime_lower,
  exists_crossComponent_smallTime_lower, exists_corkscrew_ball_transitionProb_lower}`: proved in
  standard Lean axioms, spectral, untruncated boundary-power, small-time, and corkscrew-ball
  transition corollaries.
* `min_mul_rpow_truncatedPosLog_le`, `kimKimModelProfile`, `kimKimModelKilledFamily`,
  `satisfiesKimKimBoundaryBounds_kimKimModel`,
  `satisfiesKimKimBoundaryBounds_kimKimModel_of_one_le`, `exists_satisfiesKimKimBoundaryBounds`,
  `not_satisfiesKimKimBoundaryBounds_{zero,dim_zero}`, `exists_not_satisfiesKimKimBoundaryBounds`,
  `not_exists_isJumpHuntHeatKernel_kimKim_dim_zero`: proved under standard Lean axioms, $\beta =
  2$ witnesses and sharpness counterexamples.
* `kimKim_boundary_heatKernel`: canonical proved megatheorem for `IsJumpHuntHeatKernel` ($d \ge 2$).
* `IsJumpHuntHeatKernel.{principalDirichletEigenvalue_pos_c1Holder,
  exists_untruncated_spectral_bounds_c1Holder, exists_singleComponent_smallTime_lower_c1Holder,
  exists_crossComponent_smallTime_lower_c1Holder,
  exists_corkscrew_ball_transitionProb_lower_c1Holder}`: `@[megatheorem_corollary]` consequences. -/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. standard Lean axioms Four-Regime Kim–Kim Boundary Predicate and Rate Monotonicity -/

section BoundaryBoundsPredicate
/-- Complete four-regime Kim–Kim boundary-decay Dirichlet heat-kernel specification for a killed
open-domain kernel family $p_D$ on $\mathbb{R}^d$ with tempering exponent $\beta \in [0, \infty]$,
stability index $\alpha$, and comparison rate $\gamma \ge 1$ on $C^{1,\eta}$ open sets
($\eta \in (\alpha / 2, 1]$):
1. Small-time upper bound at rescaled distance $\|x - y\| / 6$ across all $\beta \in [0, \infty]$
   and small-time lower bound across $\beta \in [0, 1]$ (all $x, y \in D$) and $\beta \in
   (1, \infty]$ ($\|x - y\| \le 4 / 5$);
2. Same-component far-field ($\|x - y\| \ge 4 / 5$) small-time lower bound when $\beta \in
   (1, \infty]$ and every connected component of $D$ is $q_1$-quasiconvex;
3. Cross-component far-field ($\|x - y\| \ge 4 / 5$) small-time lower bound when $\beta \in
   (1, \infty)$ with single-jump polynomial factor $\|x - y\|^{-d - \alpha}$ and tempering rate
   $\gamma$ at rescaled distance $\frac{5}{4}\|x - y\|$;
4. Large-time intrinsic ultracontractive spectral bounds with strictly positive principal
   eigenvalue on connected $C^{1,\eta}$ open sets contained in $B(x_0, R)$. -/
def SatisfiesKimKimBoundaryBounds {d : ℕ} (β : ℝ≥0∞) (α γ : ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  1 ≤ γ ∧
    (∀ {η r₀ Λ₀ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < T →
      ∃ C₂ ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
          (∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
            pD D t x y ≤ c * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
              stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 6)) ∧
          (∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D, (β ≤ 1 ∨ ‖x - y‖ ≤ 4 / 5) →
            c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
              stableLikeSmallTimeProfile β d α C₂ γ T t ‖x - y‖ ≤ pD D t x y)) ∧
    (1 < β → ∀ {η r₀ Λ₀ q₁ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 1 ≤ q₁ → 0 < T →
      ∃ C₃ ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        (∀ z ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D z)) →
          ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ connectedComponentIn D x, (4 / 5 : ℝ) ≤ ‖x - y‖ →
            c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
              stableLikeSmallTimeProfile β d α C₃ γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤
              pD D t x y) ∧
    (1 < β → β ≠ ⊤ → ∀ {η r₀ Λ₀ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < T →
      ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
          ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
            connectedComponentIn D x ≠ connectedComponentIn D y → (4 / 5 : ℝ) ≤ ‖x - y‖ →
              c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
                ‖x - y‖ ^ (-(d : ℝ) - α) *
                Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal) ≤ pD D t x y) ∧
    (∀ {η r₀ Λ₀ R T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < R → 0 < T →
      ∃ c ≥ 1, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → IsConnected D → D ⊆ Metric.ball x₀ R →
          0 < principalDirichletEigenvalue (pD D) D volume ∧
            SatisfiesLargeTimeSpectralBounds (pD D) D α
              (principalDirichletEigenvalue (pD D) D volume) T c)

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesKimKimBoundaryBounds`. -/
@[grind =]
lemma satisfiesKimKimBoundaryBounds_iff {d : ℕ} (β : ℝ≥0∞) (α γ : ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesKimKimBoundaryBounds β α γ pD ↔
      1 ≤ γ ∧
        (∀ {η r₀ Λ₀ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < T →
          ∃ C₂ ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
            IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
              (∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
                pD D t x y ≤ c * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
                  stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 6)) ∧
              (∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D, (β ≤ 1 ∨ ‖x - y‖ ≤ 4 / 5) →
                c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
                  stableLikeSmallTimeProfile β d α C₂ γ T t ‖x - y‖ ≤ pD D t x y)) ∧
        (1 < β → ∀ {η r₀ Λ₀ q₁ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 1 ≤ q₁ → 0 < T →
          ∃ C₃ ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
            IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
            (∀ z ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D z)) →
              ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ connectedComponentIn D x, (4 / 5 : ℝ) ≤ ‖x - y‖ →
                c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
                  stableLikeSmallTimeProfile β d α C₃ γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤
                  pD D t x y) ∧
        (1 < β → β ≠ ⊤ → ∀ {η r₀ Λ₀ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < T →
          ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
            IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
              ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
                connectedComponentIn D x ≠ connectedComponentIn D y → (4 / 5 : ℝ) ≤ ‖x - y‖ →
                  c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
                    ‖x - y‖ ^ (-(d : ℝ) - α) *
                    Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal) ≤ pD D t x y) ∧
        (∀ {η r₀ Λ₀ R T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < R → 0 < T →
          ∃ c ≥ 1, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {D : Set (EuclideanSpace ℝ (Fin d))},
            IsC1HolderOpenSet η r₀ Λ₀ D → IsConnected D → D ⊆ Metric.ball x₀ R →
              0 < principalDirichletEigenvalue (pD D) D volume ∧
                SatisfiesLargeTimeSpectralBounds (pD D) D α
                  (principalDirichletEigenvalue (pD D) D volume) T c) :=
  Iff.rfl

/-- Rate $\gamma = 0$ never satisfies `ProbabilityTheory.SatisfiesKimKimBoundaryBounds` since
$\gamma \ge 1$ is required. -/
@[simp]
theorem not_satisfiesKimKimBoundaryBounds_rate_zero {d : ℕ} (β : ℝ≥0∞) (α : ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ SatisfiesKimKimBoundaryBounds β α 0 pD := fun h ↦ by linarith [h.1]

private lemma inv_mul_boundaryFactor_mul_mono {d : ℕ} {α c₁ c₂ Q₁ Q₂ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hc₁ : 1 ≤ c₁) (hc : c₁ ≤ c₂) (hQ₂ : 0 ≤ Q₂) (hQ : Q₂ ≤ Q₁) :
    c₂⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * Q₂ ≤
      c₁⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * Q₁ := by
  have hc_inv : c₂⁻¹ ≤ c₁⁻¹ :=
    (inv_le_inv₀ (zero_lt_one.trans_le (hc₁.trans hc)) (zero_lt_one.trans_le hc₁)).mpr hc
  have hbf : 0 ≤ dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y :=
    mul_nonneg (dirichletBoundaryFactor_nonneg α D t x) (dirichletBoundaryFactor_nonneg α D t y)
  calc c₂⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * Q₂
      = c₂⁻¹ * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y) * Q₂ := by ring
    _ ≤ c₁⁻¹ * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y) * Q₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc_inv hbf) hQ hQ₂
          (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hc₁)) hbf)
    _ = c₁⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * Q₁ := by ring

/-- Monotonicity of `ProbabilityTheory.SatisfiesKimKimBoundaryBounds` in the comparison rate
$\gamma_1 \le \gamma_2$. -/
theorem SatisfiesKimKimBoundaryBounds.mono_rate {d : ℕ} {β : ℝ≥0∞} {α γ₁ γ₂ : ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : γ₁ ≤ γ₂) (hKK : SatisfiesKimKimBoundaryBounds β α γ₁ pD) :
    SatisfiesKimKimBoundaryBounds β α γ₂ pD := by
  obtain ⟨hγ₁, hp1, hp2, hp3, hp4⟩ := hKK
  have hγ_inv : γ₂⁻¹ ≤ γ₁⁻¹ := (inv_le_inv₀ (by linarith) (by linarith)).mpr hγ
  refine ⟨hγ₁.trans hγ, ?_, ?_, ?_, hp4⟩
  · intro η r₀ Λ₀ T hη₀ hη₁ hr₀ hΛ₀ hT
    obtain ⟨C₂, hC₂, c, hc, hb⟩ := hp1 hη₀ hη₁ hr₀ hΛ₀ hT
    refine ⟨C₂, hC₂, c, hc, fun {D} hD hDc ↦
      ⟨fun t ht x hx y hy ↦ ?_, fun t ht x hx y hy hcnd ↦ ?_⟩⟩
    · exact ((hb hD hDc).1 t ht x hx y hy).trans (mul_le_mul_of_nonneg_left
        (stableLikeSmallTimeProfile_anti_param β d α (le_refl C₂⁻¹) hγ_inv ht.1 ht.2 (‖x - y‖ / 6))
        (mul_nonneg (mul_nonneg (zero_le_one.trans hc) (dirichletBoundaryFactor_nonneg _ _ _ _))
          (dirichletBoundaryFactor_nonneg _ _ _ _)))
    · exact (inv_mul_boundaryFactor_mul_mono hc le_rfl
        (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
        (stableLikeSmallTimeProfile_anti_param β d α (le_refl C₂) hγ ht.1 ht.2 ‖x - y‖)).trans
        ((hb hD hDc).2 t ht x hx y hy hcnd)
  · intro hβ1 η r₀ Λ₀ q₁ T hη₀ hη₁ hr₀ hΛ₀ hq₁ hT
    obtain ⟨C₃, hC₃, c, hc, hb⟩ := hp2 hβ1 hη₀ hη₁ hr₀ hΛ₀ hq₁ hT
    exact ⟨C₃, hC₃, c, hc, fun {D} hD hDc hqc t ht x hx y hy hfar ↦
      (inv_mul_boundaryFactor_mul_mono hc le_rfl (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
        (stableLikeSmallTimeProfile_anti_param β d α (le_refl C₃) hγ ht.1 ht.2
          ((5 / 4 : ℝ) * ‖x - y‖))).trans (hb hD hDc hqc t ht x hx y hy hfar)⟩
  · intro hβ1 hβt η r₀ Λ₀ T hη₀ hη₁ hr₀ hΛ₀ hT
    obtain ⟨c, hc, hb⟩ := hp3 hβ1 hβt hη₀ hη₁ hr₀ hΛ₀ hT
    refine ⟨c, hc, fun {D} hD hDc t ht x hx y hy hne hfar ↦ ?_⟩
    have hrp0 : 0 ≤ ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal := Real.rpow_nonneg (by positivity) _
    have hpref : 0 ≤ c⁻¹ * dirichletBoundaryFactor α D t x *
        dirichletBoundaryFactor α D t y * t * ‖x - y‖ ^ (-(d : ℝ) - α) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hc))
        (dirichletBoundaryFactor_nonneg _ _ _ _)) (dirichletBoundaryFactor_nonneg _ _ _ _)) ht.1.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hpref).trans
      (hb hD hDc t ht x hx y hy hne hfar)

end BoundaryBoundsPredicate

/-! ### 2. standard Lean axioms Structural Corollaries -/

section StructuralCorollaries

variable {d : ℕ} {β : ℝ≥0∞} {α γ : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma SatisfiesKimKimBoundaryBounds.bounded_connected_spectral_aux
    (hKK : SatisfiesKimKimBoundaryBounds β α γ pD) {η r₀ Λ₀ T : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsC1HolderOpenSet η r₀ Λ₀ D) (hD_conn : IsConnected D)
    (hD_bdd : Bornology.IsBounded D) (hT : 0 < T) :
    0 < principalDirichletEigenvalue (pD D) D volume ∧
      ∃ c ≥ 1, SatisfiesLargeTimeSpectralBounds (pD D) D α
        (principalDirichletEigenvalue (pD D) D volume) T c := by
  obtain ⟨R₀, hR₀⟩ := hD_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨c, hc, hsp⟩ := hKK.2.2.2.2 hη₀ hη₁ hD.r0_pos hD.lambda_pos
    (zero_lt_one.trans_le (le_max_right R₀ 1)) hT
  obtain ⟨heig, hbounds⟩ :=
    hsp 0 hD hD_conn (hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1)))
  exact ⟨heig, c, hc, hbounds⟩

/-- Strict positivity of `ProbabilityTheory.principalDirichletEigenvalue` on any bounded connected
$C^{1,\eta}$ open set $D \subseteq \mathbb{R}^d$. -/
theorem SatisfiesKimKimBoundaryBounds.principalDirichletEigenvalue_pos
    (hKK : SatisfiesKimKimBoundaryBounds β α γ pD) {η r₀ Λ₀ : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsC1HolderOpenSet η r₀ Λ₀ D) (hD_conn : IsConnected D)
    (hD_bdd : Bornology.IsBounded D) :
    0 < principalDirichletEigenvalue (pD D) D volume :=
  (hKK.bounded_connected_spectral_aux hη₀ hη₁ hD hD_conn hD_bdd zero_lt_one).1

/-- Large-time intrinsic ultracontractive spectral bounds on any bounded connected $C^{1,\eta}$
open set $D \subseteq \mathbb{R}^d$. -/
theorem SatisfiesKimKimBoundaryBounds.exists_largeTimeSpectralBounds
    (hKK : SatisfiesKimKimBoundaryBounds β α γ pD) {η r₀ Λ₀ T : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsC1HolderOpenSet η r₀ Λ₀ D) (hD_conn : IsConnected D)
    (hD_bdd : Bornology.IsBounded D) (hT : 0 < T) :
    ∃ c ≥ 1, SatisfiesLargeTimeSpectralBounds (pD D) D α
      (principalDirichletEigenvalue (pD D) D volume) T c :=
  (hKK.bounded_connected_spectral_aux hη₀ hη₁ hD hD_conn hD_bdd hT).2

/-- Untruncated $\delta_D(x)^{\alpha / 2}\,\delta_D(y)^{\alpha / 2}$ large-time spectral bounds on
connected $C^{1,\eta}$ open sets $D \subseteq B(x_0, R)$ ($R > 0$) in dimension $d \ge 1$. -/
theorem SatisfiesKimKimBoundaryBounds.exists_untruncated_spectral_bounds (hd : 1 ≤ d)
    (hα₀ : 0 < α) (hKK : SatisfiesKimKimBoundaryBounds β α γ pD) {η r₀ Λ₀ R T : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hR : 0 < R) (hT : 0 < T) :
    ∃ c ≥ 1, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → IsConnected D → D ⊆ Metric.ball x₀ R →
        ∀ t ≥ T, ∀ x ∈ D, ∀ y ∈ D,
          c⁻¹ * Real.exp (-principalDirichletEigenvalue (pD D) D volume * t) *
            boundaryDist D x ^ (α / 2) * boundaryDist D y ^ (α / 2) ≤ pD D t x y ∧
          pD D t x y ≤
            c * Real.exp (-principalDirichletEigenvalue (pD D) D volume * t) *
              boundaryDist D x ^ (α / 2) * boundaryDist D y ^ (α / 2) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  obtain ⟨c₀, hc₀, hsp_all⟩ := hKK.2.2.2.2 hη₀ hη₁ hr₀ hΛ₀ hR hT
  let m : ℝ := min ((2 * R) ^ (-(α / 2))) (T ^ (-(1 / 2 : ℝ)))
  have hm_pos : 0 < m :=
    lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hT _)
  let M : ℝ := T ^ (-(1 / 2 : ℝ)); have hM_pos : 0 < M := Real.rpow_pos_of_pos hT _
  let c : ℝ := max 1 (max (c₀ * (m ^ 2)⁻¹) (c₀ * M ^ 2)); have hc1 : 1 ≤ c := le_max_left _ _
  refine ⟨c, hc1, fun x₀ {D} hD hD_conn hsub t ht x hx y hy ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ :=
    ((satisfiesLargeTimeSpectralBounds_iff ..).mp (hsp_all x₀ hD hD_conn hsub).2).2.2.2.2.2
      t ht x hx y hy
  set E_t := Real.exp (-principalDirichletEigenvalue (pD D) D volume * t)
  set bx := boundaryDist D x ^ (α / 2); set by_ := boundaryDist D y ^ (α / 2)
  have hE_pos : 0 < E_t := Real.exp_pos _
  have hbx0 : 0 ≤ bx := Real.rpow_nonneg (boundaryDist_nonneg D x) _
  have hby0 : 0 ≤ by_ := Real.rpow_nonneg (boundaryDist_nonneg D y) _
  constructor
  · have hc_inv : c⁻¹ ≤ c₀⁻¹ * m ^ 2 :=
      ((inv_le_inv₀ (zero_lt_one.trans_le hc1)
        (mul_pos (zero_lt_one.trans_le hc₀) (by positivity))).mpr
        ((le_max_left _ _).trans (le_max_right _ _))).trans_eq (by rw [mul_inv, inv_inv])
    have hprod := mul_le_mul
      (mul_rpow_boundaryDist_le_dirichletBoundaryFactor_of_subset_ball hα₀ hR hT hsub hx)
      (mul_rpow_boundaryDist_le_dirichletBoundaryFactor_of_subset_ball hα₀ hR hT hsub hy)
      (by positivity) (dirichletBoundaryFactor_nonneg _ _ _ _)
    have h1 := mul_le_mul_of_nonneg_right hc_inv (by positivity : 0 ≤ E_t * bx * by_)
    have h2 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ c₀⁻¹ * E_t)
    linarith
  · have hc_ge : c₀ * M ^ 2 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    have hprod := mul_le_mul (dirichletBoundaryFactor_le_rpow_boundaryDist hα₀ hT D x)
      (dirichletBoundaryFactor_le_rpow_boundaryDist hα₀ hT D y)
      (dirichletBoundaryFactor_nonneg _ _ _ _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ c₀ * E_t)
    have h2 := mul_le_mul_of_nonneg_right hc_ge (by positivity : 0 ≤ E_t * bx * by_)
    linarith

/-- Sub-exponential ($\beta \le 1$) small-time Dirichlet heat-kernel lower bound at rescaled
distance $\frac{5}{4}\|x - y\|$, without requiring component quasiconvexity. -/
theorem SatisfiesKimKimBoundaryBounds.exists_smallTime_lower_of_le_one (hα₀ : 0 < α)
    (hKK : SatisfiesKimKimBoundaryBounds β α γ pD) (hβ1 : β ≤ 1) {η r₀ Λ₀ T : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hT : 0 < T) :
    ∃ C_s ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
          c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            stableLikeSmallTimeProfile β d α C_s γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤ pD D t x y := by
  obtain ⟨C₂, hC₂, c₁, hc₁, hpart1⟩ := hKK.2.1 hη₀ hη₁ hr₀ hΛ₀ hT
  let K : ℝ := (5 / 4 : ℝ) ^ ((d : ℝ) + α)
  have hK_ge1 : 1 ≤ K :=
    Real.one_le_rpow (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  refine ⟨C₂, hC₂, c₁ * K, one_le_mul_of_one_le_of_one_le hc₁ hK_ge1,
    fun {D} hD hDc t ht x hx y hy ↦ ?_⟩
  have hlo := (hpart1 hD hDc).2 t ht x hx y hy (Or.inl hβ1); have ht0 : 0 < t := ht.1
  set w := dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y
  have hw_nn : 0 ≤ w :=
    mul_nonneg (dirichletBoundaryFactor_nonneg _ _ _ _) (dirichletBoundaryFactor_nonneg _ _ _ _)
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, mul_zero, stableLikeSmallTimeProfile_zero_right ht0 hT] at hlo ⊢
    exact (inv_mul_boundaryFactor_mul_mono hc₁
      (le_mul_of_one_le_right (zero_le_one.trans hc₁) hK_ge1)
      (Real.rpow_nonneg ht0.le _) le_rfl).trans hlo
  · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht0 hT hr] at hlo
    rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht0 hT (by positivity)]
    have hK_inv : K⁻¹ = (5 / 4 : ℝ) ^ (-(d : ℝ) - α) := by
      dsimp [K]; rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    have hexp_le : Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal) ≤
        Real.exp (-γ * ‖x - y‖ ^ β.toReal) :=
      Real.exp_le_exp.mpr (by
        have := Real.rpow_le_rpow hr.le (by linarith : ‖x - y‖ ≤ (5 / 4 : ℝ) * ‖x - y‖)
          (ENNReal.toReal_nonneg (a := β))
        nlinarith [hKK.1])
    set Q := min (t ^ (-(d : ℝ) / α)) (t * ((5 / 4 : ℝ) * ‖x - y‖) ^ (-(d : ℝ) - α) *
      Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal))
    have hmin_cmp : K⁻¹ * Q ≤ min (t ^ (-(d : ℝ) / α))
        (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-γ * ‖x - y‖ ^ β.toReal)) := by
      dsimp only [Q]; rw [mul_min_of_nonneg _ _ (by positivity)]
      refine min_le_min (mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _)
        (inv_le_one_of_one_le₀ hK_ge1)) ?_
      rw [Real.mul_rpow (by norm_num) hr.le]
      have hk1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK_ge1
      have h1 : K⁻¹ * (5 / 4 : ℝ) ^ (-(d : ℝ) - α) ≤ 1 := by
        rw [← hK_inv]; exact (mul_le_of_le_one_right (by positivity) hk1).trans hk1
      have h2 := mul_le_mul h1 (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        (by positivity : 0 ≤ t * ‖x - y‖ ^ (-(d : ℝ) - α) *
          Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal)) zero_le_one
      linarith
    have hstep := mul_le_mul_of_nonneg_left hmin_cmp (by positivity : 0 ≤ c₁⁻¹ * w)
    exact ((by dsimp [w]; rw [mul_inv]; ring : (c₁ * K)⁻¹ * dirichletBoundaryFactor α D t x *
      dirichletBoundaryFactor α D t y * Q = c₁⁻¹ * w * (K⁻¹ * Q)).trans_le hstep).trans
      ((by dsimp [w]; ring : c₁⁻¹ * w * _ = _).trans_le hlo)

/-- Single-component small-time Dirichlet heat-kernel lower bound for $\beta > 1$ assuming
$q_1$-quasiconvexity of only the `connectedComponentIn` of $x$ in $D$, derived by restricting
the far-field regime to that single $C^{1,\eta}$ connected component via domain monotonicity. -/
theorem SatisfiesKimKimBoundaryBounds.exists_singleComponent_smallTime_lower_of_gt_one
    (hα₀ : 0 < α) (hfk : IsConservativeKilledHeatKernelFamily p pD)
    (hKK : SatisfiesKimKimBoundaryBounds β α γ pD) (hβ1 : 1 < β) {η r₀ Λ₀ q₁ T : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hq₁ : 1 ≤ q₁) (hT : 0 < T) :
    ∃ C_s ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D x) →
          ∀ y ∈ connectedComponentIn D x,
            c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
              stableLikeSmallTimeProfile β d α C_s γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤ pD D t x y := by
  obtain ⟨C₂, hC₂, c₁, hc₁, hpart1⟩ := hKK.2.1 hη₀ hη₁ hr₀ hΛ₀ hT
  obtain ⟨C₃, hC₃, c₂, hc₂, hp2⟩ :=
    hKK.2.2.1 hβ1 hη₀ hη₁ (mul_pos (corkscrewConst_pos hΛ₀) hr₀) hΛ₀ hq₁ hT
  refine ⟨max C₂ C₃, hC₂.trans (le_max_left _ _), max c₁ c₂, hc₁.trans (le_max_left _ _),
    fun {D} hD hDc t ht x hx hqc y hy_comp ↦ ?_⟩
  have hy : y ∈ D := connectedComponentIn_subset D x hy_comp; have ht0 : 0 < t := ht.1
  by_cases hfar : (4 / 5 : ℝ) ≤ ‖x - y‖
  · let U : Set (EuclideanSpace ℝ (Fin d)) := connectedComponentIn D x
    have hU := hD.connectedComponentIn x; have hUc := compl_connectedComponentIn_nonempty hDc x
    have hcomp_eq : ∀ z ∈ U, connectedComponentIn U z = U := fun z hz ↦
      Subset.antisymm (connectedComponentIn_subset U z)
        ((isConnected_connectedComponentIn_iff.mpr hx).isPreconnected.subset_connectedComponentIn
          hz Subset.rfl)
    have hxU : x ∈ U := mem_connectedComponentIn hx
    have hlo := hp2 hU hUc (fun z hz ↦ (hcomp_eq z hz).symm ▸ hqc) t ht x hxU y
      (by rw [hcomp_eq x hxU]; exact hy_comp) hfar
    have hbf_eq : ∀ z ∈ U, dirichletBoundaryFactor α U t z = dirichletBoundaryFactor α D t z :=
      fun z hz ↦ by
        rw [dirichletBoundaryFactor_of_pos _ _ ht0, dirichletBoundaryFactor_of_pos _ _ ht0,
          boundaryDist_connectedComponentIn_eq hDc hz]
    rw [hbf_eq x hxU, hbf_eq y hy_comp] at hlo
    exact (inv_mul_boundaryFactor_mul_mono hc₂ (le_max_right c₁ c₂)
      (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
      (stableLikeSmallTimeProfile_anti_param β d α (le_max_right C₂ C₃) (le_refl γ) ht0 ht.2
        ((5 / 4 : ℝ) * ‖x - y‖))).trans
      (hlo.trans (hfk.le_of_subset hU.isOpen hD.isOpen (connectedComponentIn_subset D x) ht0 x y))
  · push Not at hfar
    have hlo := (hpart1 hD hDc).2 t ht x hx y hy (Or.inr hfar.le)
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, norm_zero, mul_zero,
        stableLikeSmallTimeProfile_zero_right ht0 hT] at hlo ⊢
      exact (inv_mul_boundaryFactor_mul_mono hc₁ (le_max_left c₁ c₂)
        (Real.rpow_nonneg ht0.le _) le_rfl).trans hlo
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht0 hT hr (by linarith)] at hlo
      rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht0 hT (by positivity) (by linarith)]
      have hmin_le : min (t ^ (-(d : ℝ) / α)) (t * ((5 / 4 : ℝ) * ‖x - y‖) ^ (-(d : ℝ) - α)) ≤
          min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
        min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr (by linarith)
          (by linarith [Nat.cast_nonneg (α := ℝ) d])) ht0.le)
      exact (inv_mul_boundaryFactor_mul_mono hc₁ (le_max_left c₁ c₂)
        (le_min (Real.rpow_nonneg ht0.le _) (by positivity)) hmin_le).trans hlo

/-- Unified single-component small-time Dirichlet heat-kernel lower bound across all
$\beta \in [0, \infty]$ whenever `connectedComponentIn D x` is $q_1$-quasiconvex. -/
theorem SatisfiesKimKimBoundaryBounds.exists_singleComponent_smallTime_lower (hα₀ : 0 < α)
    (hfk : IsConservativeKilledHeatKernelFamily p pD)
    (hKK : SatisfiesKimKimBoundaryBounds β α γ pD) {η r₀ Λ₀ q₁ T : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hq₁ : 1 ≤ q₁) (hT : 0 < T) :
    ∃ C_s ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D x) →
          ∀ y ∈ connectedComponentIn D x,
            c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
              stableLikeSmallTimeProfile β d α C_s γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤ pD D t x y := by
  by_cases hβ1 : β ≤ 1
  · obtain ⟨C_s, hC_s, c, hc, hle⟩ :=
      hKK.exists_smallTime_lower_of_le_one hα₀ hβ1 hη₀ hη₁ hr₀ hΛ₀ hT
    exact ⟨C_s, hC_s, c, hc, fun hD hDc t ht x hx _ y hy ↦
      hle hD hDc t ht x hx y (connectedComponentIn_subset _ _ hy)⟩
  · exact hKK.exists_singleComponent_smallTime_lower_of_gt_one hα₀ hfk (not_le.mp hβ1)
      hη₀ hη₁ hr₀ hΛ₀ hq₁ hT

/-- Unified cross-component small-time Dirichlet heat-kernel lower bound for $\beta \in (1, \infty)$
across all $x, y \in D$ in distinct connected components of $D$, removing the $\|x - y\| \ge 4 / 5$
side condition via component separation `IsC1HolderOpenSet.le_dist_of_connectedComponentIn_ne`. -/
theorem SatisfiesKimKimBoundaryBounds.exists_crossComponent_smallTime_lower (hα₀ : 0 < α)
    (hKK : SatisfiesKimKimBoundaryBounds β α γ pD) (hβ1 : 1 < β) (hβt : β ≠ ⊤)
    {η r₀ Λ₀ T : ℝ} (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hT : 0 < T) :
    ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
          connectedComponentIn D x ≠ connectedComponentIn D y →
            c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
              ‖x - y‖ ^ (-(d : ℝ) - α) *
              Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal) ≤ pD D t x y := by
  obtain ⟨_, _, c₁, hc₁, hpart1⟩ := hKK.2.1 hη₀ hη₁ hr₀ hΛ₀ hT
  obtain ⟨c₃, hc₃, hpart3⟩ := hKK.2.2.2.1 hβ1 hβt hη₀ hη₁ hr₀ hΛ₀ hT
  let r_sep : ℝ := corkscrewConst Λ₀ * r₀
  have hr_sep_pos : 0 < r_sep := mul_pos (corkscrewConst_pos hΛ₀) hr₀
  let m_sep : ℝ := min (T ^ (-(d : ℝ) / α - 1) * r_sep ^ ((d : ℝ) + α)) 1
  have hm_sep_pos : 0 < m_sep :=
    lt_min (mul_pos (Real.rpow_pos_of_pos hT _) (Real.rpow_pos_of_pos hr_sep_pos _)) zero_lt_one
  let c_fin : ℝ := max c₃ (c₁ * m_sep⁻¹); have hc_fin : 1 ≤ c_fin := hc₃.trans (le_max_left _ _)
  refine ⟨c_fin, hc_fin, fun {D} hD hDc t ht x hx y hy hne ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  set w := dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y
  have hw_nn : 0 ≤ w :=
    mul_nonneg (dirichletBoundaryFactor_nonneg _ _ _ _) (dirichletBoundaryFactor_nonneg _ _ _ _)
  by_cases hfar : (4 / 5 : ℝ) ≤ ‖x - y‖
  · have hc_inv : c_fin⁻¹ ≤ c₃⁻¹ :=
      (inv_le_inv₀ (zero_lt_one.trans_le hc_fin) (zero_lt_one.trans_le hc₃)).mpr (le_max_left _ _)
    have hr_nn : 0 ≤ ‖x - y‖ ^ (-(d : ℝ) - α) := Real.rpow_nonneg (norm_nonneg _) _
    exact ((mul_le_mul_of_nonneg_right hc_inv (by positivity : 0 ≤ w * t *
        ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal))).trans_eq'
        (by dsimp [w]; ring)).trans
      ((hpart3 hD hDc t ht x hx y hy hne hfar).trans_eq' (by dsimp [w]; ring))
  · push Not at hfar
    have hsep : r_sep ≤ ‖x - y‖ := hD.le_dist_of_connectedComponentIn_ne hx hy hne
    have hr_pos : 0 < ‖x - y‖ := hr_sep_pos.trans_le hsep
    have hlo := (hpart1 hD hDc).2 t ht x hx y hy (Or.inr hfar.le)
    rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht0 hT hr_pos (by linarith)] at hlo
    have hdiag_ge : T ^ (-(d : ℝ) / α - 1) * t ≤ t ^ (-(d : ℝ) / α) := by
      have hexp : -(d : ℝ) / α - 1 ≤ 0 := by
        rw [neg_div]; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) d) hα₀.le]
      calc T ^ (-(d : ℝ) / α - 1) * t
          ≤ t ^ (-(d : ℝ) / α - 1) * t ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht0 ht.2 hexp) ht0.le
        _ = t ^ (-(d : ℝ) / α) := by rw [← Real.rpow_add ht0]; ring_nf
    have hr_prod : r_sep ^ ((d : ℝ) + α) * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ 1 := by
      have h1 := Real.rpow_le_rpow hr_sep_pos.le hsep (by positivity : (0 : ℝ) ≤ (d : ℝ) + α)
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr_pos.le _)).trans_eq (by
        rw [← Real.rpow_add hr_pos, (by ring : (d : ℝ) + α + (-(d : ℝ) - α) = 0), Real.rpow_zero])
    have hmin_ge : m_sep * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) ≤
        min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
      le_min (by
        have h1 := mul_le_mul_of_nonneg_right (min_le_left _ _ : m_sep ≤ _)
          (by positivity : 0 ≤ t * ‖x - y‖ ^ (-(d : ℝ) - α))
        have h2 := mul_le_mul hdiag_ge hr_prod (by positivity) (Real.rpow_nonneg ht0.le _)
        linarith) (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
    have hexp_le1 : Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := Real.rpow_nonneg (by positivity : 0 ≤ (5 / 4 : ℝ) * ‖x - y‖) β.toReal
        nlinarith [hKK.1])
    have hc_inv : c_fin⁻¹ ≤ c₁⁻¹ * m_sep :=
      ((inv_le_inv₀ (zero_lt_one.trans_le hc_fin)
        (mul_pos (zero_lt_one.trans_le hc₁) (inv_pos.mpr hm_sep_pos))).mpr
        (le_max_right _ _)).trans_eq (by rw [mul_inv_rev, inv_inv, mul_comm])
    have hstep1 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_inv hw_nn)
      (by positivity : 0 ≤ t * ‖x - y‖ ^ (-(d : ℝ) - α))) hexp_le1 (Real.exp_pos _).le
      (by positivity)
    have hstep2 := mul_le_mul_of_nonneg_left hmin_ge (by positivity : 0 ≤ c₁⁻¹ * w)
    dsimp [w] at hstep1 hstep2; linarith

/-- Corkscrew-ball large-time spectral transition probability lower bound on any bounded connected
component $U$ of a $C^{1,\eta}$ open set $D \subseteq \mathbb{R}^d$ containing an interior ball
$B(z_0, r_c)$ ($r_c > 0$). -/
theorem SatisfiesKimKimBoundaryBounds.exists_corkscrew_ball_transitionProb_lower (hα₀ : 0 < α)
    (hfk : IsConservativeKilledHeatKernelFamily p pD)
    (hKK : SatisfiesKimKimBoundaryBounds β α γ pD) {η r₀ Λ₀ : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1)
    {D U : Set (EuclideanSpace ℝ (Fin d))} (hD : IsC1HolderOpenSet η r₀ Λ₀ D)
    (hDc : Dᶜ.Nonempty) (hU_comp : ∃ x₀ ∈ D, U = connectedComponentIn D x₀)
    (hU_bdd : Bornology.IsBounded U) {z₀ : EuclideanSpace ℝ (Fin d)} {r_c T : ℝ}
    (hr_c : 0 < r_c) (hball_U : Metric.ball z₀ r_c ⊆ U) (hT : 0 < T) :
    ∃ c > 0, ∀ t ≥ T, ∀ x ∈ U,
      c * dirichletBoundaryFactor α D T x *
        Real.exp (-principalDirichletEigenvalue (pD U) U volume * t) ≤
        transitionProb (pD D) t x (Metric.ball z₀ (r_c / 2)) volume := by
  obtain ⟨x₀, hx₀, rfl⟩ := hU_comp
  let U := connectedComponentIn D x₀; have hU_c1 := hD.connectedComponentIn x₀
  have hU_sub_D : U ⊆ D := connectedComponentIn_subset D x₀
  have hUc : Uᶜ.Nonempty := compl_connectedComponentIn_nonempty hDc x₀
  obtain ⟨c_sp, hc_sp, hsp⟩ := hKK.exists_largeTimeSpectralBounds hη₀ hη₁ hU_c1
    (isConnected_connectedComponentIn_iff.mpr hx₀) hU_bdd hT
  let B_half : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball z₀ (r_c / 2)
  have hB_half_sub_U : B_half ⊆ U := (Metric.ball_subset_ball (by linarith)).trans hball_U
  let w_c : ℝ := (min 1 ((r_c / 2) / T ^ α⁻¹)) ^ (α / 2)
  have hw_c_pos : 0 < w_c := Real.rpow_pos_of_pos
    (lt_min zero_lt_one (div_pos (by positivity) (Real.rpow_pos_of_pos hT _))) _
  have hbf_B : ∀ y ∈ B_half, w_c ≤ dirichletBoundaryFactor α U T y := fun y hy ↦ by
    rw [dirichletBoundaryFactor_of_pos α U hT y]
    have hsub_y : Metric.ball y (r_c / 2) ⊆ U := fun q hq ↦ hball_U (Metric.mem_ball.mpr
      (by linarith [dist_triangle q y z₀, Metric.mem_ball.mp hy, Metric.mem_ball.mp hq]))
    exact Real.rpow_le_rpow
      (le_min zero_le_one (div_nonneg (by positivity) (Real.rpow_nonneg hT.le _)))
      (min_le_min le_rfl (div_le_div_of_nonneg_right
        ((ball_subset_iff_le_boundaryDist hUc).mp hsub_y) (Real.rpow_nonneg hT.le _)))
      (by positivity)
  have hvol_pos : 0 < volume.real B_half := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by positivity))).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  refine ⟨c_sp⁻¹ * w_c * volume.real B_half,
    by have := zero_lt_one.trans_le hc_sp; positivity, fun t ht x hxU ↦ ?_⟩
  have ht0 : 0 < t := hT.trans_le ht
  have hpU := hfk.isSymmetricSubMarkovDensity hU_c1.isOpen
  set eig := principalDirichletEigenvalue (pD U) U volume
  have hpt : ∀ y ∈ B_half,
      c_sp⁻¹ * Real.exp (-eig * t) * dirichletBoundaryFactor α D T x * w_c ≤ pD U t x y :=
    fun y hy ↦ by
      have hlo := (((satisfiesLargeTimeSpectralBounds_iff ..).mp hsp).2.2.2.2.2 t ht x hxU y
        (hB_half_sub_U hy)).1
      rw [dirichletBoundaryFactor_of_pos _ _ hT, boundaryDist_connectedComponentIn_eq hDc hxU,
        ← dirichletBoundaryFactor_of_pos _ _ hT] at hlo
      exact (mul_le_mul_of_nonneg_left (hbf_B y hy) (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hc_sp)) (Real.exp_pos _).le)
        (dirichletBoundaryFactor_nonneg _ _ _ _))).trans hlo
  have hint_tr : volume.real B_half *
        (c_sp⁻¹ * Real.exp (-eig * t) * dirichletBoundaryFactor α D T x * w_c) ≤
      transitionProb (pD U) t x B_half volume := by
    rw [transitionProb_apply]
    simpa only [setIntegral_const, smul_eq_mul] using setIntegral_mono_on
      (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      (hpU.integrableOn_set ht0 x B_half) measurableSet_ball hpt
  exact (hint_tr.trans (hfk.isKilledSubMarkovFamily.transitionProb_mono_domain
    hU_c1.isOpen hD.isOpen hU_sub_D ht0 x B_half)).trans_eq' (by ring)

end StructuralCorollaries

/-! ### 3. standard Lean axioms Super-Exponential Model Witnesses and Sharpness Counterexamples
-/

section WitnessesAndCounterexamples

/-- Submultiplicative rescaling inequality for the Gaussian-log exponent
$\min(r\,\log_+(u)^{1/2},\,r^2)$ when $u_1 \le B\,u_2$ ($B \ge 1$) and $\log_+(u_2) \ge b > 0$. -/
theorem min_mul_rpow_truncatedPosLog_le {r₁ r₂ u₁ u₂ B b : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hB : 1 ≤ B) (hu : u₁ ≤ B * u₂)
    (hb_pos : 0 < b) (hb : b ≤ truncatedPosLog u₂) :
    min (r₁ * truncatedPosLog u₁ ^ (1 / 2 : ℝ)) (r₁ ^ 2) ≤
      (1 + Real.log B / b) * min (r₂ * truncatedPosLog u₂ ^ (1 / 2 : ℝ)) (r₂ ^ 2) := by
  let C : ℝ := 1 + Real.log B / b; have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hC1 : 1 ≤ C := by linarith [div_nonneg (Real.log_nonneg hB) hb_pos.le]
  have hstep := (monotone_truncatedPosLog hu).trans (truncatedPosLog_le_log_add_inv_mul hB (B * u₂))
  rw [inv_mul_cancel_left₀ hB0.ne'] at hstep
  have hlog : truncatedPosLog u₁ ≤ C * truncatedPosLog u₂ := by
    calc truncatedPosLog u₁ ≤ Real.log B + truncatedPosLog u₂ := hstep
      _ = (Real.log B / b) * b + truncatedPosLog u₂ := by rw [div_mul_cancel₀ _ hb_pos.ne']
      _ ≤ (Real.log B / b) * truncatedPosLog u₂ + truncatedPosLog u₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hb
            (div_nonneg (Real.log_nonneg hB) hb_pos.le)) le_rfl
      _ = C * truncatedPosLog u₂ := by dsimp [C]; ring
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_min_of_nonneg _ _ (zero_le_one.trans hC1)]
  refine min_le_min ?_
    ((pow_le_pow_left₀ hr₁ hr 2).trans (le_mul_of_one_le_left (sq_nonneg r₂) hC1))
  have hsq := Real.sqrt_le_sqrt hlog; rw [Real.sqrt_mul (zero_le_one.trans hC1)] at hsq
  have hC_sq : Real.sqrt C ≤ C := (Real.sqrt_le_left (zero_le_one.trans hC1)).mpr (by nlinarith)
  calc r₁ * Real.sqrt (truncatedPosLog u₁)
      ≤ r₂ * (C * Real.sqrt (truncatedPosLog u₂)) :=
        mul_le_mul hr (hsq.trans (mul_le_mul_of_nonneg_right hC_sq (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _) (hr₁.trans hr)
    _ = C * (r₂ * Real.sqrt (truncatedPosLog u₂)) := by ring

/-- Explicit super-exponential ($\beta = 2, \alpha = 1, \gamma = 1$) spatial-temporal model profile
on $D \subseteq \mathbb{R}^d$, separating same-component log-tempered decay from cross-component
single-jump Gaussian-tempered decay on $\|x - y\| \ge 1$. -/
noncomputable def kimKimModelProfile (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if connectedComponentIn D x = connectedComponentIn D y ∨ ‖x - y‖ < 1 then
    stableLikeSmallTimeProfile 2 d 1 1 1 (Real.exp 1) (min t 1) ‖x - y‖
  else
    min t 1 * ‖x - y‖ ^ (-(d : ℝ) - 1) * Real.exp (-((5 / 4 : ℝ) * ‖x - y‖) ^ (2 : ℝ))

/-- Diagonal evaluation of `ProbabilityTheory.kimKimModelProfile`. -/
@[simp] lemma kimKimModelProfile_self (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kimKimModelProfile d D t x x =
      stableLikeSmallTimeProfile 2 d 1 1 1 (Real.exp 1) (min t 1) 0 := by
  simp [kimKimModelProfile]

/-- Evaluation of `ProbabilityTheory.kimKimModelProfile` on points in the same component. -/
lemma kimKimModelProfile_of_connectedComponentIn_eq (d : ℕ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (t : ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    (hsame : connectedComponentIn D x = connectedComponentIn D y) :
    kimKimModelProfile d D t x y =
      stableLikeSmallTimeProfile 2 d 1 1 1 (Real.exp 1) (min t 1) ‖x - y‖ := by
  simp [kimKimModelProfile, hsame]

/-- Evaluation of `ProbabilityTheory.kimKimModelProfile` at distance $\|x - y\| < 1$. -/
lemma kimKimModelProfile_of_lt_one (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) {x y : EuclideanSpace ℝ (Fin d)} (hr : ‖x - y‖ < 1) :
    kimKimModelProfile d D t x y =
      stableLikeSmallTimeProfile 2 d 1 1 1 (Real.exp 1) (min t 1) ‖x - y‖ := by
  simp [kimKimModelProfile, hr]

/-- Evaluation of `ProbabilityTheory.kimKimModelProfile` across distinct components at distance
$\ge 1$. -/
lemma kimKimModelProfile_of_connectedComponentIn_ne (d : ℕ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (t : ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    (hdiff : connectedComponentIn D x ≠ connectedComponentIn D y) (hr : 1 ≤ ‖x - y‖) :
    kimKimModelProfile d D t x y =
      min t 1 * ‖x - y‖ ^ (-(d : ℝ) - 1) * Real.exp (-((5 / 4 : ℝ) * ‖x - y‖) ^ (2 : ℝ)) := by
  simp [kimKimModelProfile, hdiff, not_lt_of_ge hr]

/-- Nonnegativity of `ProbabilityTheory.kimKimModelProfile` for $t \ge 0$. -/
theorem kimKimModelProfile_nonneg (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    {t : ℝ} (ht : 0 ≤ t) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ kimKimModelProfile d D t x y := by
  dsimp [kimKimModelProfile]; split_ifs
  · exact stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _
  · exact mul_nonneg (mul_nonneg (le_min ht zero_le_one)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.exp_pos _).le

/-- Strict positivity of `ProbabilityTheory.kimKimModelProfile` for every $t > 0$. -/
theorem kimKimModelProfile_pos (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < kimKimModelProfile d D t x y := by
  have hτ0 : 0 < min t 1 := lt_min ht zero_lt_one
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  dsimp [kimKimModelProfile]; split_ifs with hcond
  · by_cases hxy : x = y
    · subst hxy; rw [sub_self, norm_zero, stableLikeSmallTimeProfile_zero_right hτ0 he_pos]
      exact Real.rpow_pos_of_pos hτ0 _
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      by_cases hr1 : ‖x - y‖ < 1
      · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one (by norm_num) hτ0 he_pos hr hr1]
        exact lt_min (Real.rpow_pos_of_pos hτ0 _) (mul_pos hτ0 (Real.rpow_pos_of_pos hr _))
      · rw [stableLikeSmallTimeProfile_of_Ioo_one_top (by norm_num) (by norm_num) hτ0 he_pos
          (not_lt.mp hr1)]
        exact mul_pos hτ0 (Real.exp_pos _)
  · push Not at hcond
    exact mul_pos (mul_pos hτ0 (Real.rpow_pos_of_pos (zero_lt_one.trans_le hcond.2) _))
      (Real.exp_pos _)

/-- Explicit boundary-weighted killed kernel family realizing all four regimes of
`ProbabilityTheory.SatisfiesKimKimBoundaryBounds` at $\beta = 2$, $\alpha = 1$, and $\gamma = 1$. -/
noncomputable def kimKimModelKilledFamily {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then
    Real.exp (-t) * globalDirichletBoundaryFactor 1 D t x *
      globalDirichletBoundaryFactor 1 D t y * kimKimModelProfile d D t x y
  else 0

/-- Vanishing of `ProbabilityTheory.kimKimModelKilledFamily` at $t = 0$. -/
@[simp] lemma kimKimModelKilledFamily_zero {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : kimKimModelKilledFamily D 0 x y = 0 := by
  simp [kimKimModelKilledFamily]

/-- Vanishing of `ProbabilityTheory.kimKimModelKilledFamily` at nonpositive time $t \le 0$. -/
lemma kimKimModelKilledFamily_of_nonpos {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {t : ℝ} (ht : t ≤ 0) (x y : EuclideanSpace ℝ (Fin d)) :
    kimKimModelKilledFamily D t x y = 0 := by
  simp [kimKimModelKilledFamily, not_lt.mpr ht]

/-- Evaluation of `ProbabilityTheory.kimKimModelKilledFamily` at positive time $t > 0$. -/
lemma kimKimModelKilledFamily_of_pos {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    kimKimModelKilledFamily D t x y =
      Real.exp (-t) * globalDirichletBoundaryFactor 1 D t x *
        globalDirichletBoundaryFactor 1 D t y * kimKimModelProfile d D t x y := by
  simp [kimKimModelKilledFamily, ht]

/-- Strict positivity of `ProbabilityTheory.kimKimModelKilledFamily` on $(0, \infty) \times D
\times D$ for every open set $D \subsetneq \mathbb{R}^d$. -/
theorem kimKimModelKilledFamily_pos {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hDc : Dᶜ.Nonempty) {t : ℝ} (ht : 0 < t)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hy : y ∈ D) :
    0 < kimKimModelKilledFamily D t x y := by
  rw [kimKimModelKilledFamily_of_pos D ht x y]
  have hgx := (dirichletBoundaryFactor_pos 1 hD hDc ht hx).trans_le
    (dirichletBoundaryFactor_le_globalDirichletBoundaryFactor zero_le_one D t x)
  have hgy := (dirichletBoundaryFactor_pos 1 hD hDc ht hy).trans_le
    (dirichletBoundaryFactor_le_globalDirichletBoundaryFactor zero_le_one D t y)
  exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) hgx) hgy) (kimKimModelProfile_pos d D ht x y)

private lemma le_max_one_mul_min {t T : ℝ} (ht : t ∈ Ioc 0 T) : t ≤ max 1 T * min t 1 := by
  rcases le_or_gt t 1 with ht1 | ht1
  · simpa [min_eq_left ht1] using le_mul_of_one_le_left ht.1.le (le_max_left 1 T)
  · simpa [min_eq_right ht1.le] using ht.2.trans (le_max_right 1 T)

private lemma inv_max_one_mul_le_min {t T : ℝ} (ht : t ∈ Ioc 0 T) : (max 1 T)⁻¹ * t ≤ min t 1 :=
  (inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_left 1 T))).mpr (le_max_one_mul_min ht)

private lemma le_rpow_neg_dim_of_le_one (d : ℕ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    τ ≤ τ ^ (-(d : ℝ)) :=
  hτ1.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ0 hτ1
    (neg_nonpos.mpr (Nat.cast_nonneg d)))

private lemma profile2_lt_one {d : ℕ} {C₂ γ T t r : ℝ}
    (ht : 0 < t) (hT : 0 < T) (hr0 : 0 < r) (hr1 : r < 1) :
    stableLikeSmallTimeProfile 2 d 1 C₂ γ T t r =
      min (t ^ (-(d : ℝ))) (t * r ^ (-(d : ℝ) - 1)) := by
  rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one (by norm_num) ht hT hr0 hr1, div_one]

private lemma profile2_ge_one {d : ℕ} {C₂ γ T t r : ℝ}
    (ht : 0 < t) (hT : 0 < T) (hr1 : 1 ≤ r) :
    stableLikeSmallTimeProfile 2 d 1 C₂ γ T t r =
      t * Real.exp (-(C₂ * min (r * (truncatedPosLog (T * r / t)) ^ (1 / 2 : ℝ)) (r ^ 2))) := by
  rw [stableLikeSmallTimeProfile_of_Ioo_one_top (by norm_num) ENNReal.ofNat_ne_top ht hT hr1]
  norm_num

private lemma exp_neg_mul_min_log_le_one {c r u : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Real.exp (-(c * min (r * (truncatedPosLog u) ^ (1 / 2 : ℝ)) (r ^ 2))) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (le_min
    (mul_nonneg hr (Real.rpow_nonneg (truncatedPosLog_nonneg _) _)) (sq_nonneg r))))

/-- Small-time upper bound for `ProbabilityTheory.kimKimModelProfile` at rescaled distance
$\|x - y\| / 6$ on $(0, T]$. -/
theorem kimKimModelProfile_upper (d : ℕ) {T : ℝ}
    (D : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    kimKimModelProfile d D t x y ≤
      max 1 T ^ d *
        stableLikeSmallTimeProfile 2 d 1 (1 + Real.log (max 1 T))⁻¹ 1⁻¹ T t (‖x - y‖ / 6) := by
  have hT : 0 < T := ht.1.trans_le ht.2; have hτ0 : 0 < min t 1 := lt_min ht.1 zero_lt_one
  let K : ℝ := max 1 T; have hK1 : 1 ≤ K := le_max_left _ _; have hKd : 1 ≤ K ^ d := one_le_pow₀ hK1
  let C₂ : ℝ := 1 + Real.log K; have hC₂ : 1 ≤ C₂ := by linarith [Real.log_nonneg hK1]
  have hτ_ub : (min t 1) ^ (-(d : ℝ)) ≤ K ^ d * t ^ (-(d : ℝ)) := by
    by_cases ht1 : t ≤ 1
    · rw [min_eq_left ht1]; exact le_mul_of_one_le_left (Real.rpow_nonneg ht.1.le _) hKd
    · rw [min_eq_right (not_le.mp ht1).le, Real.one_rpow]
      have hpow : K ^ (-(d : ℝ)) ≤ t ^ (-(d : ℝ)) := Real.rpow_le_rpow_of_nonpos ht.1
        (ht.2.trans (le_max_right 1 T)) (neg_nonpos.mpr (Nat.cast_nonneg d))
      calc (1 : ℝ) = K ^ (d : ℝ) * K ^ (-(d : ℝ)) := by
            rw [← Real.rpow_add (zero_lt_one.trans_le hK1), add_neg_cancel, Real.rpow_zero]
        _ ≤ K ^ d * t ^ (-(d : ℝ)) := by
            rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hprof : stableLikeSmallTimeProfile 2 d 1 1 1 (Real.exp 1) (min t 1) ‖x - y‖ ≤
      K ^ d * stableLikeSmallTimeProfile 2 d 1 C₂⁻¹ 1⁻¹ T t (‖x - y‖ / 6) := by
    by_cases hxy : x = y
    · subst hxy
      simpa only [sub_self, norm_zero, zero_div, div_one,
        stableLikeSmallTimeProfile_zero_right hτ0 (Real.exp_pos 1),
        stableLikeSmallTimeProfile_zero_right ht.1 hT] using hτ_ub
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hr6 : 0 < ‖x - y‖ / 6 := by positivity
      by_cases hr1 : ‖x - y‖ < 1
      · rw [profile2_lt_one hτ0 (Real.exp_pos 1) hr hr1, profile2_lt_one ht.1 hT hr6 (by linarith),
          mul_min_of_nonneg _ _ (zero_le_one.trans hKd)]
        refine min_le_min hτ_ub ((mul_le_mul (min_le_left t 1)
          (Real.rpow_le_rpow_of_nonpos hr6 (by linarith)
            (by linarith [Nat.cast_nonneg (α := ℝ) d]))
          (Real.rpow_nonneg hr.le _) ht.1.le).trans
          (le_mul_of_one_le_left (mul_nonneg ht.1.le (Real.rpow_nonneg hr6.le _)) hKd))
      · push Not at hr1; by_cases hr6_1 : ‖x - y‖ / 6 < 1
        · rw [profile2_ge_one hτ0 (Real.exp_pos 1) hr1, profile2_lt_one ht.1 hT hr6 hr6_1,
            mul_min_of_nonneg _ _ (zero_le_one.trans hKd)]
          refine (mul_le_of_le_one_right hτ0.le
            (exp_neg_mul_min_log_le_one zero_le_one hr.le)).trans (le_min
            ((le_rpow_neg_dim_of_le_one d hτ0 (min_le_right t 1)).trans hτ_ub) ?_)
          exact ((min_le_left t 1).trans (le_mul_of_one_le_right ht.1.le
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr6 hr6_1.le
              (by linarith [Nat.cast_nonneg (α := ℝ) d])))).trans
            (le_mul_of_one_le_left (mul_nonneg ht.1.le (Real.rpow_nonneg hr6.le _)) hKd)
        · push Not at hr6_1
          rw [profile2_ge_one hτ0 (Real.exp_pos 1) hr1, profile2_ge_one ht.1 hT hr6_1, one_mul]
          have hl1 : 1 ≤ truncatedPosLog (Real.exp 1 * ‖x - y‖ / min t 1) :=
            (by rw [truncatedPosLog_of_one_le (Real.one_le_exp zero_le_one), Real.log_exp] :
              (1 : ℝ) = truncatedPosLog (Real.exp 1)).trans_le
              (monotone_truncatedPosLog ((le_div_iff₀ hτ0).mpr
                (by nlinarith [Real.exp_pos 1, min_le_right t 1])))
          have hr6_le : ‖x - y‖ / 6 ≤ ‖x - y‖ := by linarith
          have hu : T * (‖x - y‖ / 6) / t ≤ K * (Real.exp 1 * ‖x - y‖ / min t 1) := by
            have h1 : T ≤ K * Real.exp 1 := (le_max_right 1 T).trans
              (le_mul_of_one_le_right (zero_le_one.trans hK1) (Real.one_le_exp zero_le_one))
            calc T * (‖x - y‖ / 6) / t
                ≤ T * ‖x - y‖ / min t 1 := (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hr6_le hT.le) ht.1.le).trans
                  (div_le_div_of_nonneg_left (by positivity) hτ0 (min_le_left t 1))
              _ ≤ (K * Real.exp 1) * ‖x - y‖ / min t 1 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hr.le) hτ0.le
              _ = K * (Real.exp 1 * ‖x - y‖ / min t 1) := by ring
          have hm := min_mul_rpow_truncatedPosLog_le hr6.le hr6_le hK1 hu zero_lt_one hl1
          rw [div_one] at hm
          have hm' := (inv_mul_le_iff₀ (zero_lt_one.trans_le hC₂)).mpr hm
          exact (mul_le_mul (min_le_left t 1) (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_pos _).le ht.1.le).trans
            (le_mul_of_one_le_left (mul_nonneg ht.1.le (Real.exp_pos _).le) hKd)
  dsimp only [kimKimModelProfile]; split_ifs with hcond
  · exact hprof
  · push Not at hcond; refine le_trans ?_ hprof
    rw [profile2_ge_one hτ0 (Real.exp_pos 1) hcond.2, one_mul, Real.rpow_two]
    have hrp : ‖x - y‖ ^ (-(d : ℝ) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hcond.2 (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hexp : Real.exp (-((5 / 4 : ℝ) * ‖x - y‖) ^ 2) ≤
        Real.exp (-(min (‖x - y‖ * (truncatedPosLog (Real.exp 1 * ‖x - y‖ / min t 1)) ^ (1 / 2 : ℝ))
          (‖x - y‖ ^ 2))) :=
      Real.exp_le_exp.mpr (neg_le_neg ((min_le_right _ _).trans (by nlinarith [hcond.2])))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hrp hτ0.le) hexp (Real.exp_pos _).le
      (mul_nonneg hτ0.le zero_le_one)).trans_eq (by rw [mul_one])

/-- Short-range ($\|x - y\| \le 4 / 5$) small-time lower bound for
`ProbabilityTheory.kimKimModelProfile` on $(0, T]$. -/
theorem kimKimModelProfile_lower_short (d : ℕ) {T : ℝ}
    (D : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : t ∈ Ioc 0 T)
    {x y : EuclideanSpace ℝ (Fin d)} (hle45 : ‖x - y‖ ≤ 4 / 5) (C₂ : ℝ) :
    (max 1 T)⁻¹ * stableLikeSmallTimeProfile 2 d 1 C₂ 1 T t ‖x - y‖ ≤
      kimKimModelProfile d D t x y := by
  have hT : 0 < T := ht.1.trans_le ht.2; have hK1 : 1 ≤ max 1 T := le_max_left _ _
  have hτ0 : 0 < min t 1 := lt_min ht.1 zero_lt_one; have hlt1 : ‖x - y‖ < 1 := by linarith
  rw [kimKimModelProfile_of_lt_one d D t hlt1]
  have hdiag : (max 1 T)⁻¹ * t ^ (-(d : ℝ)) ≤ (min t 1) ^ (-(d : ℝ)) :=
    (mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _) (inv_le_one_of_one_le₀ hK1)).trans
      (Real.rpow_le_rpow_of_nonpos hτ0 (min_le_left t 1) (neg_nonpos.mpr (Nat.cast_nonneg d)))
  by_cases hxy : x = y
  · subst hxy
    simpa only [sub_self, norm_zero, div_one,
      stableLikeSmallTimeProfile_zero_right hτ0 (Real.exp_pos 1),
      stableLikeSmallTimeProfile_zero_right ht.1 hT] using hdiag
  · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [profile2_lt_one hτ0 (Real.exp_pos 1) hr hlt1, profile2_lt_one ht.1 hT hr hlt1,
      mul_min_of_nonneg _ _ (inv_nonneg.mpr (zero_le_one.trans hK1))]
    refine min_le_min hdiag ?_
    exact (by ring : (max 1 T)⁻¹ * (t * ‖x - y‖ ^ (-(d : ℝ) - 1)) =
      ((max 1 T)⁻¹ * t) * ‖x - y‖ ^ (-(d : ℝ) - 1)).trans_le
      (mul_le_mul_of_nonneg_right (inv_max_one_mul_le_min ht) (Real.rpow_nonneg hr.le _))

/-- Same-component far-field ($\|x - y\| \ge 4 / 5$) small-time lower bound for
`ProbabilityTheory.kimKimModelProfile` on $(0, T]$. -/
theorem kimKimModelProfile_lower_same (d : ℕ) (T : ℝ) :
    ∃ C₃ ≥ 1, ∀ (D : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ}, t ∈ Ioc 0 T →
      ∀ {x y : EuclideanSpace ℝ (Fin d)},
        connectedComponentIn D x = connectedComponentIn D y → (4 / 5 : ℝ) ≤ ‖x - y‖ →
        (max 1 T)⁻¹ * stableLikeSmallTimeProfile 2 d 1 C₃ 1 T t ((5 / 4 : ℝ) * ‖x - y‖) ≤
          kimKimModelProfile d D t x y := by
  let K : ℝ := max 1 T; have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let M : ℝ := max 1 (Real.exp 1 * max 1 T⁻¹); have hM1 : 1 ≤ M := le_max_left _ _
  have hl54 : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  let C₃ : ℝ := 1 + Real.log M / Real.log (5 / 4 : ℝ)
  have hC₃ : 1 ≤ C₃ := by linarith [div_nonneg (Real.log_nonneg hM1) hl54.le]
  refine ⟨C₃, hC₃, fun D {t} ht {x y} hsame hfar ↦ ?_⟩
  have hT : 0 < T := ht.1.trans_le ht.2; have hτ0 : 0 < min t 1 := lt_min ht.1 zero_lt_one
  rw [kimKimModelProfile_of_connectedComponentIn_eq d t hsame]
  set r' : ℝ := (5 / 4 : ℝ) * ‖x - y‖; have hr'1 : 1 ≤ r' := by dsimp [r']; linarith
  rw [profile2_ge_one ht.1 hT hr'1]
  by_cases hr1 : ‖x - y‖ < 1
  · have hr : 0 < ‖x - y‖ := by linarith
    rw [profile2_lt_one hτ0 (Real.exp_pos 1) hr hr1]
    have hτ_min : min t 1 ≤ min ((min t 1) ^ (-(d : ℝ))) (min t 1 * ‖x - y‖ ^ (-(d : ℝ) - 1)) :=
      le_min (le_rpow_neg_dim_of_le_one d hτ0 (min_le_right t 1))
        (le_mul_of_one_le_right hτ0.le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le
          (by linarith [Nat.cast_nonneg (α := ℝ) d])))
    exact ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.1.le
        (exp_neg_mul_min_log_le_one (zero_le_one.trans hC₃) (by positivity)))
      (inv_nonneg.mpr hK_pos.le)).trans (inv_max_one_mul_le_min ht)).trans hτ_min
  · push Not at hr1
    rw [profile2_ge_one hτ0 (Real.exp_pos 1) hr1, one_mul]
    have hlb : Real.log (5 / 4 : ℝ) ≤ truncatedPosLog (T * r' / t) :=
      (truncatedPosLog_of_one_le (by norm_num)).symm.trans_le
        (monotone_truncatedPosLog ((le_div_iff₀ ht.1).mpr (by dsimp [r']; nlinarith [ht.2])))
    have hrr' : ‖x - y‖ ≤ r' := by dsimp only [r']; linarith
    have hu : Real.exp 1 * ‖x - y‖ / min t 1 ≤ M * (T * r' / t) := by
      by_cases ht1 : t ≤ 1
      · rw [min_eq_left ht1]
        have hMT : Real.exp 1 * T⁻¹ ≤ M :=
          (mul_le_mul_of_nonneg_left (le_max_right 1 T⁻¹) (Real.exp_pos 1).le).trans
            (le_max_right _ _)
        have h1 : Real.exp 1 ≤ M * T := ((by field_simp [hT.ne'] :
          Real.exp 1 = (Real.exp 1 * T⁻¹) * T).trans_le (mul_le_mul_of_nonneg_right hMT hT.le))
        exact (div_le_div_of_nonneg_right
          (mul_le_mul h1 hrr' (by linarith) (by positivity)) ht.1.le).trans_eq (by ring)
      · rw [min_eq_right (not_le.mp ht1).le, div_one]
        have h1 : Real.exp 1 ≤ M :=
          (le_mul_of_one_le_right (Real.exp_pos 1).le (le_max_left 1 T⁻¹)).trans (le_max_right _ _)
        calc Real.exp 1 * ‖x - y‖
            ≤ M * r' := mul_le_mul h1 hrr' (by linarith) (zero_le_one.trans hM1)
          _ ≤ M * ((T / t) * r') := mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (by positivity) ((one_le_div ht.1).mpr ht.2))
              (zero_le_one.trans hM1)
          _ = M * (T * r' / t) := by ring
    have hm := min_mul_rpow_truncatedPosLog_le (norm_nonneg (x - y)) hrr' hM1 hu hl54 hlb
    set E := min (r' * (truncatedPosLog (T * r' / t)) ^ (1 / 2 : ℝ)) (r' ^ 2)
    exact (by ring : K⁻¹ * (t * Real.exp (-(C₃ * E))) = (K⁻¹ * t) * Real.exp (-(C₃ * E))).trans_le
      (mul_le_mul (inv_max_one_mul_le_min ht) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le hτ0.le)

/-- Cross-component far-field ($\|x - y\| \ge 4 / 5$) small-time lower bound for
`ProbabilityTheory.kimKimModelProfile` on $(0, T]$. -/
theorem kimKimModelProfile_lower_diff (d : ℕ) (T : ℝ) :
    ∃ A ≥ 1, ∀ (D : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ}, t ∈ Ioc 0 T →
      ∀ {x y : EuclideanSpace ℝ (Fin d)},
        connectedComponentIn D x ≠ connectedComponentIn D y → (4 / 5 : ℝ) ≤ ‖x - y‖ →
        A⁻¹ * (t * ‖x - y‖ ^ (-(d : ℝ) - 1) *
          Real.exp (-1 * ((5 / 4 : ℝ) * ‖x - y‖) ^ (2 : ℝ))) ≤
          kimKimModelProfile d D t x y := by
  let K : ℝ := max 1 T; have hK1 : 1 ≤ K := le_max_left _ _
  let S : ℝ := (5 / 4 : ℝ) ^ ((d : ℝ) + 1)
  have hS1 : 1 ≤ S := Real.one_le_rpow (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  let A : ℝ := K * S; have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hK1 hS1
  have hA_K : A⁻¹ ≤ K⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hK1)).mpr
    (le_mul_of_one_le_right (zero_le_one.trans hK1) hS1)
  refine ⟨A, hA, fun D {t} ht {x y} hdiff hfar ↦ ?_⟩
  have hτ0 : 0 < min t 1 := lt_min ht.1 zero_lt_one; have hr : 0 < ‖x - y‖ := by linarith
  have hrp0 : 0 ≤ ‖x - y‖ ^ (-(d : ℝ) - 1) := Real.rpow_nonneg hr.le _
  by_cases hr1 : ‖x - y‖ < 1
  · rw [kimKimModelProfile_of_lt_one d D t hr1, profile2_lt_one hτ0 (Real.exp_pos 1) hr hr1]
    have hexp1 : Real.exp (-1 * ((5 / 4 : ℝ) * ‖x - y‖) ^ (2 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_one_mul (((5 / 4 : ℝ) * ‖x - y‖) ^ (2 : ℝ)) ▸
        neg_nonpos.mpr (Real.rpow_nonneg (by positivity) _))
    have hrp : ‖x - y‖ ^ (-(d : ℝ) - 1) ≤ S := (Real.rpow_le_rpow_of_nonpos (by norm_num) hfar
      (by linarith [Nat.cast_nonneg (α := ℝ) d])).trans_eq (by
        dsimp [S]; rw [(by norm_num : (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring)
    refine le_min ?_ ?_
    · have h1 : A⁻¹ * (t * ‖x - y‖ ^ (-(d : ℝ) - 1) *
          Real.exp (-1 * ((5 / 4 : ℝ) * ‖x - y‖) ^ (2 : ℝ))) ≤ A⁻¹ * (K * min t 1 * S * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (le_max_one_mul_min ht) hrp hrp0
          (by positivity)) hexp1 (Real.exp_pos _).le (by positivity))
          (inv_nonneg.mpr (zero_le_one.trans hA))
      exact (h1.trans_eq (by dsimp [A]; field_simp [(zero_lt_one.trans_le hA).ne'])).trans
        (le_rpow_neg_dim_of_le_one d hτ0 (min_le_right t 1))
    · have hprod0 : 0 ≤ t * ‖x - y‖ ^ (-(d : ℝ) - 1) *
          Real.exp (-1 * ((5 / 4 : ℝ) * ‖x - y‖) ^ (2 : ℝ)) :=
        mul_nonneg (mul_nonneg ht.1.le hrp0) (Real.exp_pos _).le
      exact ((mul_le_mul hA_K (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg ht.1.le hrp0))
        hprod0 (inv_nonneg.mpr (zero_le_one.trans hK1))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (inv_max_one_mul_le_min ht) hrp0)
  · push Not at hr1
    rw [kimKimModelProfile_of_connectedComponentIn_ne d t hdiff hr1, neg_one_mul]
    have hprod0 : 0 ≤ t * ‖x - y‖ ^ (-(d : ℝ) - 1) *
        Real.exp (-((5 / 4 : ℝ) * ‖x - y‖) ^ (2 : ℝ)) :=
      mul_nonneg (mul_nonneg ht.1.le hrp0) (Real.exp_pos _).le
    exact ((mul_le_mul_of_nonneg_right hA_K hprod0).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_max_one_mul_le_min ht) hrp0)
        (Real.exp_pos _).le)

/-- Diagonal Lebesgue integrability of `ProbabilityTheory.kimKimModelKilledFamily` for $t > 0$ on
any bounded measurable set $D \subseteq \mathbb{R}^d$. -/
theorem integrableOn_diag_kimKimModel {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D) {t : ℝ} (ht0 : 0 < t) :
    IntegrableOn (fun x ↦ kimKimModelKilledFamily D t x x) D volume := by
  have hfn : (fun x ↦ kimKimModelKilledFamily D t x x) = fun x ↦
      Real.exp (-t) * dirichletBoundaryFactor 1 D (min 1 t) x *
        dirichletBoundaryFactor 1 D (min 1 t) x * (min t 1) ^ (-(d : ℝ) / 1) := by
    ext x
    rw [kimKimModelKilledFamily_of_pos D ht0 x x, kimKimModelProfile_self,
      stableLikeSmallTimeProfile_zero_right (lt_min ht0 zero_lt_one) (Real.exp_pos 1),
      globalDirichletBoundaryFactor_of_pos 1 D ht0 x,
      dirichletBoundaryFactor_of_pos 1 D (lt_min zero_lt_one ht0) x,
      inv_one, Real.rpow_one, Real.rpow_one]
  rw [hfn]
  refine (integrableOn_const (C := Real.exp (-t) * (min t 1) ^ (-(d : ℝ) / 1))
    hD_bdd.measure_lt_top.ne).mono'
    (((measurable_const.mul (measurable_dirichletBoundaryFactor 1 D (min 1 t))).mul
      (measurable_dirichletBoundaryFactor 1 D (min 1 t))).mul
        measurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hD_meas] with x _
  have hbf0 := dirichletBoundaryFactor_nonneg 1 D (min 1 t) x
  have hbf1 := dirichletBoundaryFactor_le_one zero_le_one D (min 1 t) x
  have hrp0 : 0 ≤ (min t 1) ^ (-(d : ℝ) / 1) := Real.rpow_nonneg (lt_min ht0 zero_lt_one).le _
  have hsq1 : dirichletBoundaryFactor 1 D (min 1 t) x *
      dirichletBoundaryFactor 1 D (min 1 t) x ≤ 1 := (mul_le_of_le_one_right hbf0 hbf1).trans hbf1
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hbf0) hbf0) hrp0)]
  exact ((mul_le_mul_of_nonneg_left hsq1 (mul_nonneg (Real.exp_pos _).le hrp0)).trans_eq
    (mul_one _)).trans_eq' (by ring)

/-- Exact unit principal Dirichlet eigenvalue for `ProbabilityTheory.kimKimModelKilledFamily` on
any nonempty bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem principalDirichletEigenvalue_kimKimModel {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_ne : D.Nonempty) :
    principalDirichletEigenvalue (kimKimModelKilledFamily D) D volume = 1 := by
  have hsp0 := satisfiesLargeTimeSpectralBounds_spectralModelKernel hD_open.measurableSet
    hD_bdd zero_lt_one zero_lt_one zero_lt_one
  have hcongr : ∀ᶠ t : ℝ in atTop,
      -Real.log (∫ x in D, kimKimModelKilledFamily D t x x) / t =
        -Real.log (∫ x in D, spectralModelKernel D 1 1 1 t x x) / t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hint : (∫ x in D, kimKimModelKilledFamily D t x x) =
        ∫ x in D, spectralModelKernel D 1 1 1 t x x := by
      refine setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ ?_
      rw [kimKimModelKilledFamily_of_pos D ht0 x x, kimKimModelProfile_self,
        spectralModelKernel_of_pos D 1 1 1 ht0 x x, min_eq_right ht1,
        stableLikeSmallTimeProfile_zero_right zero_lt_one (Real.exp_pos 1),
        globalDirichletBoundaryFactor_of_one_le zero_lt_one D ht1 x,
        dirichletBoundaryFactor_of_pos 1 D zero_lt_one x]
      simp
    rw [hint]
  rw [principalDirichletEigenvalue_apply, Filter.limsup_congr hcongr,
    ← principalDirichletEigenvalue_apply,
    hsp0.principalDirichletEigenvalue_eq hd hD_open hD_bdd hD_ne]

/-- Large-time spectral bounds at unit decay rate for `ProbabilityTheory.kimKimModelKilledFamily`
on any connected measurable set $D \subseteq B(x_0, R)$. -/
theorem satisfiesLargeTimeSpectralBounds_kimKimModel {d : ℕ} {R T : ℝ} (hT : 0 < T) :
    ∃ c ≥ 1, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {D : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet D → IsConnected D → D ⊆ Metric.ball x₀ R →
        SatisfiesLargeTimeSpectralBounds (kimKimModelKilledFamily D) D 1 1 T c := by
  let τ₀ : ℝ := min T 1; have hτ₀ : 0 < τ₀ := lt_min hT zero_lt_one
  have hτ₀1 : τ₀ ≤ 1 := min_le_right _ _
  have hmin_T_pos : 0 < min 1 (T ^ (-(1 / 2 : ℝ))) := lt_min zero_lt_one (Real.rpow_pos_of_pos hT _)
  let B_bf : ℝ := max 1 (T ^ (-(1 / 2 : ℝ))) * (min 1 (T ^ (-(1 / 2 : ℝ))))⁻¹
  have hB_bf1 : 1 ≤ B_bf := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    ((one_le_inv₀ hmin_T_pos).mpr (min_le_left _ _))
  let P_hi : ℝ := τ₀ ^ (-(d : ℝ))
  have hP_hi1 : 1 ≤ P_hi :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ₀ hτ₀1 (neg_nonpos.mpr (Nat.cast_nonneg d))
  let P_lo_inv : ℝ := τ₀⁻¹ * Real.exp (4 * R ^ 2)
  have hPlo1 : 1 ≤ P_lo_inv :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hτ₀).mpr hτ₀1) (Real.one_le_exp (by positivity))
  let c : ℝ := B_bf ^ 2 * max P_hi P_lo_inv
  have hc1 : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB_bf1) (hP_hi1.trans (le_max_left _ _))
  refine ⟨c, hc1, fun x₀ {D} hD_meas hD_conn hsub ↦ ⟨zero_lt_one, zero_lt_one, hT, hc1,
    fun t ht ↦ integrableOn_diag_kimKimModel hD_meas (Metric.isBounded_ball.subset hsub)
      (hT.trans_le ht), fun t ht x hx y hy ↦ ?_⟩⟩
  have ht0 : 0 < t := hT.trans_le ht
  have hbf_lo : ∀ z, B_bf⁻¹ * dirichletBoundaryFactor 1 D T z ≤
      globalDirichletBoundaryFactor 1 D t z := fun z ↦ by
    rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hB_bf1)]
    exact (dirichletBoundaryFactor_le_globalDirichletBoundaryFactor zero_le_one D T z).trans
      ((globalDirichletBoundaryFactor_le_mul_of_ge zero_lt_one hT D le_rfl z).trans
        ((mul_le_mul_of_nonneg_left
          (rpow_min_one_boundaryDist_le_globalDirichletBoundaryFactor zero_le_one D ht0 z)
          (by positivity)).trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity)
              ((one_le_inv₀ hmin_T_pos).mpr (min_le_left _ _)))
            (globalDirichletBoundaryFactor_nonneg 1 D t z))))
  have hbf_hi : ∀ z, globalDirichletBoundaryFactor 1 D t z ≤
      B_bf * dirichletBoundaryFactor 1 D T z := fun z ↦
    ((globalDirichletBoundaryFactor_le_mul_of_ge zero_lt_one hT D ht z).trans
      (mul_le_mul_of_nonneg_left
        (rpow_min_one_boundaryDist_le_globalDirichletBoundaryFactor zero_le_one D hT z)
        (by positivity))).trans ((mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hmin_T_pos).mpr
          (mul_globalDirichletBoundaryFactor_le_of_mem_Ioc zero_lt_one D ⟨hT, le_rfl⟩ z))
          (by positivity)).trans_eq (by dsimp [B_bf]; ring))
  have hsame : connectedComponentIn D x = connectedComponentIn D y :=
    connectedComponentIn_eq (hD_conn.isPreconnected.subset_connectedComponentIn hx Subset.rfl hy)
  have hτ0 : 0 < min t 1 := lt_min ht0 zero_lt_one
  have hτ_ge : τ₀ ≤ min t 1 := min_le_min ht le_rfl
  have hprof_cmp : P_lo_inv⁻¹ ≤ kimKimModelProfile d D t x y ∧
      kimKimModelProfile d D t x y ≤ P_hi := by
    rw [kimKimModelProfile_of_connectedComponentIn_eq d t hsame]
    have hlo_rpow : P_lo_inv⁻¹ ≤ (min t 1) ^ (-(d : ℝ)) :=
      (inv_le_one_of_one_le₀ hPlo1).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        hτ0 (min_le_right t 1) (neg_nonpos.mpr (Nat.cast_nonneg d)))
    have hhi_rpow : (min t 1) ^ (-(d : ℝ)) ≤ P_hi :=
      Real.rpow_le_rpow_of_nonpos hτ₀ hτ_ge (neg_nonpos.mpr (Nat.cast_nonneg d))
    have hPlo_eq : P_lo_inv⁻¹ = τ₀ * Real.exp (-4 * R ^ 2) := by
      dsimp [P_lo_inv]; rw [mul_inv, inv_inv, ← Real.exp_neg, neg_mul]
    by_cases hxy : x = y
    · subst hxy
      simpa only [sub_self, norm_zero, stableLikeSmallTimeProfile_zero_right hτ0 (Real.exp_pos 1),
        div_one] using And.intro hlo_rpow hhi_rpow
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      by_cases hr1 : ‖x - y‖ < 1
      · rw [profile2_lt_one hτ0 (Real.exp_pos 1) hr hr1]
        refine ⟨le_min hlo_rpow ?_, (min_le_left _ _).trans hhi_rpow⟩
        have h1 : P_lo_inv⁻¹ ≤ τ₀ := hPlo_eq.trans_le (mul_le_of_le_one_right hτ₀.le
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg R])))
        exact (h1.trans hτ_ge).trans (le_mul_of_one_le_right hτ0.le
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le
            (by linarith [Nat.cast_nonneg (α := ℝ) d])))
      · push Not at hr1
        rw [profile2_ge_one hτ0 (Real.exp_pos 1) hr1, one_mul]
        have hr_2R : ‖x - y‖ ≤ 2 * R := by
          rw [← dist_eq_norm]
          linarith [dist_triangle_right x y x₀, Metric.mem_ball.mp (hsub hx),
            Metric.mem_ball.mp (hsub hy)]
        set E := min (‖x - y‖ * (truncatedPosLog (Real.exp 1 * ‖x - y‖ / min t 1)) ^ (1 / 2 : ℝ))
          (‖x - y‖ ^ 2)
        have hexp_lb : Real.exp (-4 * R ^ 2) ≤ Real.exp (-E) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_right (‖x - y‖ *
            (truncatedPosLog (Real.exp 1 * ‖x - y‖ / min t 1)) ^ (1 / 2 : ℝ)) (‖x - y‖ ^ 2), hr.le])
        have hexp1 : Real.exp (-E) ≤ 1 := by
          simpa only [one_mul] using exp_neg_mul_min_log_le_one (c := 1)
            (u := Real.exp 1 * ‖x - y‖ / min t 1) zero_le_one hr.le
        exact ⟨hPlo_eq.trans_le (mul_le_mul hτ_ge hexp_lb (Real.exp_pos _).le hτ0.le),
          ((mul_le_mul (min_le_right t 1) hexp1 (Real.exp_pos _).le zero_le_one).trans_eq
            (mul_one _)).trans hP_hi1⟩
  rw [kimKimModelKilledFamily_of_pos D ht0 x y, neg_one_mul]
  have hbfx0 := dirichletBoundaryFactor_nonneg 1 D T x
  have hbfy0 := dirichletBoundaryFactor_nonneg 1 D T y
  constructor
  · have hc_inv : c⁻¹ ≤ B_bf⁻¹ * B_bf⁻¹ * P_lo_inv⁻¹ := ((inv_le_inv₀ (zero_lt_one.trans_le hc1)
      (mul_pos (pow_pos (zero_lt_one.trans_le hB_bf1) 2) (zero_lt_one.trans_le hPlo1))).mpr
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))).trans_eq
      (by rw [sq, mul_inv, mul_inv])
    have hprod := mul_le_mul (mul_le_mul (hbf_lo x) (hbf_lo y) (by positivity)
      (globalDirichletBoundaryFactor_nonneg 1 D t x)) hprof_cmp.1 (by positivity)
      (mul_nonneg (globalDirichletBoundaryFactor_nonneg 1 D t x)
        (globalDirichletBoundaryFactor_nonneg 1 D t y))
    have h1 := mul_le_mul_of_nonneg_right hc_inv
      (by positivity : 0 ≤ Real.exp (-t) * dirichletBoundaryFactor 1 D T x *
        dirichletBoundaryFactor 1 D T y)
    have h2 := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-t)).le
    linarith
  · have hprod := mul_le_mul (mul_le_mul (hbf_hi x) (hbf_hi y)
      (globalDirichletBoundaryFactor_nonneg 1 D t y) (by positivity)) hprof_cmp.2
      (hprof_cmp.1.trans' (by positivity)) (by positivity)
    have hc_ge : B_bf ^ 2 * P_hi ≤ c := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-t)).le
    have h2 := mul_le_mul_of_nonneg_right hc_ge
      (by positivity : 0 ≤ Real.exp (-t) * dirichletBoundaryFactor 1 D T x *
        dirichletBoundaryFactor 1 D T y)
    linarith

private lemma kimKimModelKilledFamily_lower_of_profile_lower {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {T t c A Q : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Ioc 0 T) (hA : 1 ≤ A)
    (hc : max (Real.exp T) (((min 1 (T ^ (-(1 / 2 : ℝ))))⁻¹) ^ 2) * A ≤ c)
    (hQ : 0 ≤ Q) (hlb : A⁻¹ * Q ≤ kimKimModelProfile d D t x y) :
    c⁻¹ * dirichletBoundaryFactor 1 D t x * dirichletBoundaryFactor 1 D t y * Q ≤
      kimKimModelKilledFamily D t x y := by
  let B : ℝ := max (Real.exp T) (((min 1 (T ^ (-(1 / 2 : ℝ))))⁻¹) ^ 2)
  have hB1 : 1 ≤ B := (Real.one_le_exp (ht.1.trans_le ht.2).le).trans (le_max_left _ _)
  have hBA_pos : 0 < B * A := mul_pos (zero_lt_one.trans_le hB1) (zero_lt_one.trans_le hA)
  have hc_inv : c⁻¹ ≤ B⁻¹ * A⁻¹ :=
    ((inv_le_inv₀ (hBA_pos.trans_le hc) hBA_pos).mpr hc).trans_eq (mul_inv B A)
  have hbf0 : 0 ≤ dirichletBoundaryFactor 1 D t x * dirichletBoundaryFactor 1 D t y :=
    mul_nonneg (dirichletBoundaryFactor_nonneg 1 D t x) (dirichletBoundaryFactor_nonneg 1 D t y)
  have hprod := mul_le_mul (smallTime_boundaryFactor_prod_lower zero_le_one D ht x y) hlb
    (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hA)) hQ)
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (globalDirichletBoundaryFactor_nonneg 1 D t x))
      (globalDirichletBoundaryFactor_nonneg 1 D t y))
  rw [kimKimModelKilledFamily_of_pos D ht.1 x y]
  have h1 := mul_le_mul_of_nonneg_right hc_inv (mul_nonneg hbf0 hQ)
  linarith

/-- Base-case (under standard Lean axioms) witness: `ProbabilityTheory.kimKimModelKilledFamily`
satisfies `ProbabilityTheory.SatisfiesKimKimBoundaryBounds` at $\beta = 2$ ($1 < \beta < \infty$),
$\alpha = 1$, and $\gamma = 1$ in every dimension $d \ge 1$, non-vacuously exercising all four
regimes including the $1 < \beta$ and $\beta \ne \infty$ clauses. -/
theorem satisfiesKimKimBoundaryBounds_kimKimModel {d : ℕ} (hd : 1 ≤ d) :
    SatisfiesKimKimBoundaryBounds 2 1 1 (kimKimModelKilledFamily (d := d)) := by
  let B : ℝ → ℝ := fun T ↦ max (Real.exp T) (((min 1 (T ^ (-(1 / 2 : ℝ))))⁻¹) ^ 2)
  have hB1 : ∀ {T : ℝ}, 0 < T → 1 ≤ B T := fun hT ↦ (Real.one_le_exp hT.le).trans (le_max_left _ _)
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · intro η r₀ Λ₀ T _ _ _ _ hT
    let K : ℝ := max 1 T; have hK1 : 1 ≤ K := le_max_left 1 T
    have hKd : 1 ≤ K ^ d := one_le_pow₀ hK1
    let C₂ : ℝ := 1 + Real.log K; have hC₂ : 1 ≤ C₂ := by linarith [Real.log_nonneg hK1]
    let c : ℝ := B T * max (K ^ d) K
    refine ⟨C₂, hC₂, c, one_le_mul_of_one_le_of_one_le (hB1 hT) (hKd.trans (le_max_left _ _)),
      fun {D} _ _ ↦ ⟨fun t ht x _ y _ ↦ ?_, fun t ht x _ y _ hcond ↦ ?_⟩⟩
    · rw [kimKimModelKilledFamily_of_pos D ht.1 x y]
      have hbf0 : 0 ≤ dirichletBoundaryFactor 1 D t x * dirichletBoundaryFactor 1 D t y :=
        mul_nonneg (dirichletBoundaryFactor_nonneg 1 D t x) (dirichletBoundaryFactor_nonneg 1 D t y)
      have h1 := mul_le_mul (smallTime_boundaryFactor_prod_upper zero_lt_one D ht x y)
        (kimKimModelProfile_upper d D ht x y) (kimKimModelProfile_nonneg d D ht.1.le x y)
        (mul_nonneg (zero_le_one.trans (hB1 hT)) hbf0)
      have hc_ge : B T * K ^ d ≤ c :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans (hB1 hT))
      have hprof0 := stableLikeSmallTimeProfile_nonneg 2 d 1 C₂⁻¹ 1⁻¹ T t (‖x - y‖ / 6)
      nlinarith [mul_le_mul_of_nonneg_right hc_ge (mul_nonneg hbf0 hprof0)]
    · exact kimKimModelKilledFamily_lower_of_profile_lower ht hK1
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans (hB1 hT)))
        (stableLikeSmallTimeProfile_nonneg 2 d 1 C₂ 1 T t ‖x - y‖)
        (kimKimModelProfile_lower_short d D ht
          (hcond.resolve_left (show ¬ ((2 : ℝ≥0∞) ≤ 1) by norm_num)) C₂)
  · intro _ η r₀ Λ₀ q₁ T _ _ _ _ _ hT
    obtain ⟨C₃, hC₃, hlow⟩ := kimKimModelProfile_lower_same d T
    have hK1 : 1 ≤ max 1 T := le_max_left 1 T
    exact ⟨C₃, hC₃, B T * max 1 T, one_le_mul_of_one_le_of_one_le (hB1 hT) hK1,
      fun {D} _ _ _ t ht x _ y hy_comp hfar ↦ kimKimModelKilledFamily_lower_of_profile_lower ht hK1
        le_rfl (stableLikeSmallTimeProfile_nonneg 2 d 1 C₃ 1 T t ((5 / 4 : ℝ) * ‖x - y‖))
        (hlow D ht (connectedComponentIn_eq hy_comp) hfar)⟩
  · intro _ _ η r₀ Λ₀ T _ _ _ _ hT
    obtain ⟨A, hA1, hlow⟩ := kimKimModelProfile_lower_diff d T
    refine ⟨B T * A, one_le_mul_of_one_le_of_one_le (hB1 hT) hA1,
      fun {D} _ _ t ht x _ y _ hdiff hfar ↦ ?_⟩
    rw [ENNReal.toReal_ofNat]
    simpa only [mul_assoc] using kimKimModelKilledFamily_lower_of_profile_lower ht hA1 le_rfl
      (mul_nonneg (mul_nonneg ht.1.le (Real.rpow_nonneg (norm_nonneg _) _)) (Real.exp_pos _).le)
      (hlow D ht hdiff hfar)
  · intro η r₀ Λ₀ R T _ _ _ _ _ hT
    obtain ⟨c, hc1, hsp⟩ := satisfiesLargeTimeSpectralBounds_kimKimModel (d := d) (R := R) hT
    refine ⟨c, hc1, fun x₀ {D} hD hD_conn hsub ↦ ?_⟩
    rw [principalDirichletEigenvalue_kimKimModel hd hD.isOpen
      (Metric.isBounded_ball.subset hsub) hD_conn.nonempty]
    exact ⟨zero_lt_one, hsp x₀ hD.isOpen.measurableSet hD_conn hsub⟩

/-- Second (under standard Lean axioms) base-case witness:
`ProbabilityTheory.kimKimModelKilledFamily` satisfies
`ProbabilityTheory.SatisfiesKimKimBoundaryBounds` at $\beta = 2$, $\alpha = 1$, and every
comparison rate $\gamma \ge 1$ in every dimension $d \ge 1$. -/
theorem satisfiesKimKimBoundaryBounds_kimKimModel_of_one_le {d : ℕ} (hd : 1 ≤ d) {γ : ℝ}
    (hγ : 1 ≤ γ) :
    SatisfiesKimKimBoundaryBounds 2 1 γ (kimKimModelKilledFamily (d := d)) :=
  (satisfiesKimKimBoundaryBounds_kimKimModel hd).mono_rate hγ

/-- Explicit `Nontrivial` positive realization of `ProbabilityTheory.SatisfiesKimKimBoundaryBounds`
in dimension $d \ge 2$ with $1 < \beta < \infty$ ($\beta = 2$), $\alpha = 1$, $\gamma = 1$, and
strict positivity of $p_D$ on $(0, \infty) \times D \times D$ for every proper open set $D$. -/
theorem exists_satisfiesKimKimBoundaryBounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d))) (β : ℝ≥0∞) (α γ : ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      1 < β ∧ β ≠ ⊤ ∧ 0 < α ∧ α < 2 ∧ 1 ≤ γ ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → Dᶜ.Nonempty →
          ∀ t > 0, ∀ x ∈ D, ∀ y ∈ D, 0 < pD D t x y) ∧
        SatisfiesKimKimBoundaryBounds β α γ pD := by
  have hd1 : 1 ≤ d := by omega
  exact ⟨nontrivial_euclideanSpace_of_one_le hd1, 2, 1, 1, kimKimModelKilledFamily,
    by norm_num, by norm_num, zero_lt_one, one_lt_two, le_rfl,
    fun _ hD hDc _ ht _ hx _ hy ↦ kimKimModelKilledFamily_pos hD hDc ht hx hy,
    satisfiesKimKimBoundaryBounds_kimKimModel hd1⟩

/-- Sharpness counterexample: the identically zero kernel refutes
`ProbabilityTheory.SatisfiesKimKimBoundaryBounds` on the unit ball for every $\alpha < 2$,
$\beta \in [0, \infty]$, and $\gamma \in \mathbb{R}$. -/
theorem not_satisfiesKimKimBoundaryBounds_zero {d : ℕ} {α : ℝ} (hα₂ : α < 2)
    (β : ℝ≥0∞) (γ : ℝ) :
    ¬ SatisfiesKimKimBoundaryBounds β α γ
      (0 : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) := by
  intro hKK
  obtain ⟨Λ₀, hΛ₀, hball⟩ := exists_isC1HolderOpenSet_unitBall d
  have hD := hball 1 ⟨zero_lt_one, le_rfl⟩
  have hconn := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).isConnected
    (Metric.nonempty_ball.mpr zero_lt_one)
  obtain ⟨_, _, hsp⟩ := hKK.2.2.2.2 (η := 1) (r₀ := 1 / 2) (Λ₀ := Λ₀) (R := 1) (T := 1)
    (by linarith) le_rfl (by norm_num) hΛ₀ zero_lt_one zero_lt_one
  have heig := (hsp 0 hD hconn Subset.rfl).1
  simp at heig

/-- Sharpness counterexample in dimension $d = 0$: for every $\alpha \in (0, 2)$,
$\beta \in [0, \infty]$, and $\gamma \in \mathbb{R}$, no killed kernel family on
$\mathbb{R}^0$ satisfies `ProbabilityTheory.SatisfiesKimKimBoundaryBounds` (since the unit ball
has empty complement and zero boundary distance). -/
theorem not_satisfiesKimKimBoundaryBounds_dim_zero {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (β : ℝ≥0∞) (γ : ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin 0)) → ℝ →
      EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ) :
    ¬ SatisfiesKimKimBoundaryBounds β α γ pD := by
  intro hKK
  obtain ⟨Λ₀, hΛ₀, hball⟩ := exists_isC1HolderOpenSet_unitBall 0
  let B : Set (EuclideanSpace ℝ (Fin 0)) := Metric.ball 0 1
  have hD : IsC1HolderOpenSet 1 (1 / 2) Λ₀ B := hball 1 ⟨zero_lt_one, le_rfl⟩
  have hconn : IsConnected B := (convex_ball 0 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)
  obtain ⟨_, _, hsp⟩ := hKK.2.2.2.2 (η := 1) (r₀ := 1 / 2) (Λ₀ := Λ₀) (R := 1) (T := 1)
    (by linarith) le_rfl (by norm_num) hΛ₀ zero_lt_one zero_lt_one
  obtain ⟨heig_pos, hspec⟩ := hsp 0 hD hconn Subset.rfl
  have hB_univ : B = Set.univ := by
    ext x; simp only [B, Metric.mem_ball, mem_univ, iff_true]
    rw [Subsingleton.elim x 0, dist_self]; exact zero_lt_one
  have hbf_zero : ∀ x : EuclideanSpace ℝ (Fin 0), dirichletBoundaryFactor α B 1 x = 0 := fun x ↦ by
    rw [dirichletBoundaryFactor_of_pos α B zero_lt_one x, boundaryDist_def, hB_univ, compl_univ,
      Metric.infDist_empty, zero_div, min_eq_right zero_le_one, Real.zero_rpow (by linarith)]
  have hpD_zero : ∀ t ≥ (1 : ℝ), ∀ x ∈ B, pD B t x x = 0 := fun t ht x hx ↦ by
    have hbd := ((satisfiesLargeTimeSpectralBounds_iff ..).mp hspec).2.2.2.2.2 t ht x hx x hx
    rw [hbf_zero x, mul_zero, mul_zero] at hbd; linarith
  have heig_eq : principalDirichletEigenvalue (pD B) B volume = 0 := by
    rw [principalDirichletEigenvalue_apply]
    have hev : ∀ᶠ t : ℝ in atTop, -Real.log (∫ x in B, pD B t x x) / t = 0 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [setIntegral_congr_fun hD.isOpen.measurableSet (fun x hx ↦ hpD_zero t ht x hx)]
      simp
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  linarith

/-- Explicit `Nontrivial` negative witness for `ProbabilityTheory.SatisfiesKimKimBoundaryBounds`
in every dimension $d \ge 2$. -/
theorem exists_not_satisfiesKimKimBoundaryBounds {d : ℕ} (hd : 2 ≤ d) (γ : ℝ) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d))) (β : ℝ≥0∞) (α : ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      ¬ SatisfiesKimKimBoundaryBounds β α γ pD :=
  ⟨nontrivial_euclideanSpace_of_one_le (by omega), 2, 1, 0,
    not_satisfiesKimKimBoundaryBounds_zero one_lt_two 2 γ⟩

/-- Hypothesis sharpness counterexample in dimension $d = 0$: no Euclidean pure-jump Hunt
heat-kernel system `ProbabilityTheory.IsJumpHuntHeatKernel` exists in dimension $0$. -/
theorem not_exists_isJumpHuntHeatKernel_kimKim_dim_zero :
    ¬ ∃ (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
      (κ : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ)
      (p : ℝ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin 0)) → ℝ →
        EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ),
      IsJumpHuntHeatKernel β α ψ κ p pD := by
  rintro ⟨β, α, ψ, κ, p, pD, hsys⟩
  exact not_isAdmissibleJumpKernel_dim_zero β α ψ κ hsys.admissible

end WitnessesAndCounterexamples

/-! ### 4. Canonical Proved Megatheorem: Kim–Kim Boundary Dirichlet Heat-Kernel Estimates -/

section CanonicalMegatheorem

/-- **Kim–Kim Boundary Dirichlet Heat-Kernel Theorem** (Chen–Kim–Song, *J. Eur. Math. Soc.* 12
(2010), *Ann. Probab.* 40 (2012); Kim–Kim, *Stochastic Process. Appl.* 124 (2014); Chen–Song,
*Probab. Theory Related Fields* 108 (1997), *Math. Ann.* 312 (1998); Kim–Song, *Potential Anal.*
28 (2008)):
For every dimension $d \ge 2$ and every Euclidean symmetric pure-jump Hunt and Dynkin–Hunt killed
Dirichlet heat-kernel system `ProbabilityTheory.IsJumpHuntHeatKernel β α ψ κ p pD` on
$\mathbb{R}^d$, there exists a tempering comparison rate $\gamma \ge 1$ such that the killed
heat-kernel family $p_D$ satisfies all four regimes of
`ProbabilityTheory.SatisfiesKimKimBoundaryBounds β α γ pD` uniformly on $C^{1,\eta}$ open sets
($\eta \in (\alpha / 2, 1]$): small-time upper and short-range/sub-exponential lower bounds,
same-component far-field lower bounds on quasiconvex components for $\beta > 1$, cross-component
single-jump lower bounds for $1 < \beta < \infty$, and large-time intrinsic ultracontractive
spectral bounds with positive principal eigenvalue on bounded connected $C^{1,\eta}$ domains. -/
theorem kimKim_boundary_heatKernel {d : ℕ} (hd : 2 ≤ d) {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ ≥ 1, SatisfiesKimKimBoundaryBounds β α γ pD := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨γ_up, hγ_up1, hup_all⟩ := exists_c1Holder_smallTime_upper hd1 hsys
  obtain ⟨γ_lo, _, hlo_all⟩ := exists_c1Holder_smallTime_lower hd1 hsys
  obtain ⟨γ_cc, _, hcc_all⟩ := exists_c1Holder_crossComponent_lower hd1 hsys
  set γ : ℝ := max γ_up (max γ_lo γ_cc)
  have hγ1 : 1 ≤ γ := hγ_up1.trans (le_max_left _ _)
  refine ⟨γ, hγ1, hγ1, ?_, fun hβ1 ↦ exists_c1Holder_quasiconvex_lower hd1 hsys hβ1 γ, ?_,
    exists_c1Holder_largeTime_spectral hd1 hsys⟩
  · intro η r₀ Λ₀ T hη_lo hη_hi hr₀ hΛ₀ hT
    obtain ⟨C₂, hC₂1, c_up, hc_up1, hup⟩ := hup_all hη_lo hη_hi hr₀ hΛ₀ hT
    obtain ⟨c_lo, hc_lo1, hlo⟩ := hlo_all hη_lo hη_hi hr₀ hΛ₀ hT
    have hc1 : 1 ≤ max c_up c_lo := hc_up1.trans (le_max_left _ _)
    refine ⟨C₂, hC₂1, max c_up c_lo, hc1, fun {D} hD hDc ↦ ⟨fun t ht x hx y hy ↦ ?_,
      fun t ht x hx y hy hcase ↦ ?_⟩⟩
    · have hbf_x := dirichletBoundaryFactor_nonneg α D t x
      have hbf_y := dirichletBoundaryFactor_nonneg α D t y
      have hγ_inv := (inv_le_inv₀ (zero_lt_one.trans_le hγ1) (zero_lt_one.trans_le hγ_up1)).mpr
        (le_max_left _ _)
      exact (hup hD hDc t ht x hx y hy).trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left c_up c_lo) hbf_x) hbf_y)
        (stableLikeSmallTimeProfile_anti_param β d α le_rfl hγ_inv ht.1 ht.2 (‖x - y‖ / 6))
        (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
        (mul_nonneg (mul_nonneg (zero_le_one.trans hc1) hbf_x) hbf_y))
    · have hbf_x := dirichletBoundaryFactor_nonneg α D t x
      have hbf_y := dirichletBoundaryFactor_nonneg α D t y
      have hc_inv := (inv_le_inv₀ (zero_lt_one.trans_le hc1) (zero_lt_one.trans_le hc_lo1)).mpr
        (le_max_right c_up c_lo)
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_inv hbf_x) hbf_y)
        (stableLikeSmallTimeProfile_anti_param β d α hC₂1
          ((le_max_left _ _).trans (le_max_right _ _)) ht.1 ht.2 ‖x - y‖)
        (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hc_lo1)) hbf_x) hbf_y)).trans
        (hlo hD hDc t ht x hx y hy hcase)
  · intro hβ1 hβt η r₀ Λ₀ T hη_lo hη_hi hr₀ hΛ₀ hT
    obtain ⟨c, hc1, hcc⟩ := hcc_all hβ1 hβt hη_lo hη_hi hr₀ hΛ₀ hT
    refine ⟨c, hc1, fun {D} hD hDc t ht x hx y hy _ hxy ↦ ?_⟩
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg ((le_max_right γ_lo γ_cc).trans (le_max_right γ_up _)))
      (Real.rpow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg (x - y)))
        β.toReal))
    exact (mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (zero_le_one.trans hc1)) (dirichletBoundaryFactor_nonneg α D t x))
      (dirichletBoundaryFactor_nonneg α D t y)) ht.1.le)
      (Real.rpow_nonneg (norm_nonneg (x - y)) _))).trans (hcc hD hDc t ht x hx y hy hxy)

end CanonicalMegatheorem

end ProbabilityTheory

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 5. Direct Consequences for `IsJumpHuntHeatKernel` -/

section MegatheoremCorollaries

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Strict positivity of `ProbabilityTheory.principalDirichletEigenvalue` on every bounded
connected $C^{1,\eta}$ open set $D \subseteq \mathbb{R}^d$ ($d \ge 2$, $\eta \in (\alpha / 2, 1]$)
for any Euclidean pure-jump Hunt heat-kernel system `ProbabilityTheory.IsJumpHuntHeatKernel`. -/
theorem IsJumpHuntHeatKernel.principalDirichletEigenvalue_pos_c1Holder (hd : 2 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {η r₀ Λ₀ : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsC1HolderOpenSet η r₀ Λ₀ D) (hD_conn : IsConnected D)
    (hD_bdd : Bornology.IsBounded D) :
    0 < principalDirichletEigenvalue (pD D) D volume := by
  obtain ⟨_, _, hKK⟩ := kimKim_boundary_heatKernel hd hsys
  exact hKK.principalDirichletEigenvalue_pos hη₀ hη₁ hD hD_conn hD_bdd

/-- Untruncated $\delta_D(x)^{\alpha / 2}\,\delta_D(y)^{\alpha / 2}$ large-time spectral bounds on
connected $C^{1,\eta}$ open sets $D \subseteq B(x_0, R)$ ($d \ge 2$, $R > 0$) for any Euclidean
pure-jump Hunt heat-kernel system `ProbabilityTheory.IsJumpHuntHeatKernel`. -/
theorem IsJumpHuntHeatKernel.exists_untruncated_spectral_bounds_c1Holder (hd : 2 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {η r₀ Λ₀ R T : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hR : 0 < R) (hT : 0 < T) :
    ∃ c ≥ 1, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → IsConnected D → D ⊆ Metric.ball x₀ R →
        ∀ t ≥ T, ∀ x ∈ D, ∀ y ∈ D,
          c⁻¹ * Real.exp (-principalDirichletEigenvalue (pD D) D volume * t) *
            boundaryDist D x ^ (α / 2) * boundaryDist D y ^ (α / 2) ≤ pD D t x y ∧
          pD D t x y ≤
            c * Real.exp (-principalDirichletEigenvalue (pD D) D volume * t) *
              boundaryDist D x ^ (α / 2) * boundaryDist D y ^ (α / 2) := by
  obtain ⟨_, _, hKK⟩ := kimKim_boundary_heatKernel hd hsys
  exact hKK.exists_untruncated_spectral_bounds hsys.admissible.one_le_dim
    hsys.admissible.alpha_pos hη₀ hη₁ hr₀ hΛ₀ hR hT

/-- Unified single-component small-time Dirichlet heat-kernel lower bound on $C^{1,\eta}$ open sets
in dimension $d \ge 2$ for any `ProbabilityTheory.IsJumpHuntHeatKernel` whenever the connected
component of $x$ in $D$ is $q_1$-quasiconvex. -/
theorem IsJumpHuntHeatKernel.exists_singleComponent_smallTime_lower_c1Holder (hd : 2 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {η r₀ Λ₀ q₁ T : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hq₁ : 1 ≤ q₁) (hT : 0 < T) :
    ∃ γ ≥ 1, ∃ C_s ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D x) →
          ∀ y ∈ connectedComponentIn D x,
            c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
              stableLikeSmallTimeProfile β d α C_s γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤ pD D t x y := by
  obtain ⟨γ, hγ, hKK⟩ := kimKim_boundary_heatKernel hd hsys
  exact ⟨γ, hγ, hKK.exists_singleComponent_smallTime_lower hsys.admissible.alpha_pos
    hsys.killedFamily hη₀ hη₁ hr₀ hΛ₀ hq₁ hT⟩

/-- Unified cross-component small-time Dirichlet heat-kernel lower bound for $\beta \in (1, \infty)$
on $C^{1,\eta}$ open sets in dimension $d \ge 2$ for any `ProbabilityTheory.IsJumpHuntHeatKernel`,
uniformly across all $x, y \in D$ in distinct connected components. -/
theorem IsJumpHuntHeatKernel.exists_crossComponent_smallTime_lower_c1Holder (hd : 2 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) (hβ1 : 1 < β) (hβt : β ≠ ⊤)
    {η r₀ Λ₀ T : ℝ} (hη₀ : α / 2 < η) (hη₁ : η ≤ 1) (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hT : 0 < T) :
    ∃ γ ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
          connectedComponentIn D x ≠ connectedComponentIn D y →
            c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
              ‖x - y‖ ^ (-(d : ℝ) - α) *
              Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal) ≤ pD D t x y := by
  obtain ⟨γ, hγ, hKK⟩ := kimKim_boundary_heatKernel hd hsys
  exact ⟨γ, hγ, hKK.exists_crossComponent_smallTime_lower hsys.admissible.alpha_pos
    hβ1 hβt hη₀ hη₁ hr₀ hΛ₀ hT⟩

/-- Corkscrew-ball large-time spectral transition probability lower bound on any bounded connected
component $U$ of a $C^{1,\eta}$ open set $D \subseteq \mathbb{R}^d$ ($d \ge 2$) containing an
interior ball $B(z_0, r_c)$ ($r_c > 0$) for any `ProbabilityTheory.IsJumpHuntHeatKernel`. -/
theorem IsJumpHuntHeatKernel.exists_corkscrew_ball_transitionProb_lower_c1Holder (hd : 2 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {η r₀ Λ₀ : ℝ}
    (hη₀ : α / 2 < η) (hη₁ : η ≤ 1)
    {D U : Set (EuclideanSpace ℝ (Fin d))} (hD : IsC1HolderOpenSet η r₀ Λ₀ D)
    (hDc : Dᶜ.Nonempty) (hU_comp : ∃ x₀ ∈ D, U = connectedComponentIn D x₀)
    (hU_bdd : Bornology.IsBounded U) {z₀ : EuclideanSpace ℝ (Fin d)} {r_c T : ℝ}
    (hr_c : 0 < r_c) (hball_U : Metric.ball z₀ r_c ⊆ U) (hT : 0 < T) :
    ∃ c > 0, ∀ t ≥ T, ∀ x ∈ U,
      c * dirichletBoundaryFactor α D T x *
        Real.exp (-principalDirichletEigenvalue (pD U) U volume * t) ≤
        transitionProb (pD D) t x (Metric.ball z₀ (r_c / 2)) volume := by
  obtain ⟨_, _, hKK⟩ := kimKim_boundary_heatKernel hd hsys
  exact hKK.exists_corkscrew_ball_transitionProb_lower hsys.admissible.alpha_pos
    hsys.killedFamily hη₀ hη₁ hD hDc hU_comp hU_bdd hr_c hball_U hT

end MegatheoremCorollaries

end PaperLib.ProbabilityTheory
